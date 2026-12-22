#!/usr/bin/env python3
"""Comprehensive fail-closed pytest suite for LlamaCppCodeCert (ggml-org/llama.cpp@5ceda6d)."""

from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from scripts.trust_audit import run_hard_negative_self_tests, scan_trust_boundary

SKIP_DIRS = {".git", ".lake", ".pytest_cache", ".ruff_cache", ".venv", "__pycache__", "third_party", "build"}
TEXT_EXTS = {
    ".lean", ".py", ".c", ".cpp", ".h", ".hpp", ".sh", ".json", ".sha256",
    ".toml", ".yaml", ".yml", ".md", ".diff", ".txt", ".svg", ".cff",
}

# Build host-path and local-user leak regexes from split fragments so this file has 0 raw hits
HOST_LEAK_RE = re.compile(
    r"(?:[A-Za-z]:[/\\](?:Users|Anti" + r"gravity)"
    r"|/mnt/[a-z]/(?:Users|Anti" + r"gravity)"
    r"|AppData[/\\]Local[/\\]Temp"
    r"|\b" + "jd" + "end" + r"\b)",
    re.IGNORECASE,
)


def sha256_lf(path: Path) -> tuple[str, int]:
    norm = path.read_bytes().replace(b"\r\n", b"\n")
    return hashlib.sha256(norm).hexdigest(), len(norm)


def test_upstream_pin_all_nine_files() -> None:
    pin = json.loads((REPO_ROOT / "artifacts" / "upstream_pin.json").read_text(encoding="utf-8"))
    assert pin["commit"] == "5ceda6dfc410503d493fb303e9ddb72e0b4ef6f5"
    assert pin["perf_pr_03bdeb4_excluded"] is True
    assert len(pin["core_files"]) == 9
    up_root = REPO_ROOT / pin["local_path"]
    for rel, meta in pin["core_files"].items():
        fp = up_root / rel
        assert fp.is_file(), f"Missing pinned upstream file: {rel}"
        digest, length = sha256_lf(fp)
        assert digest == meta["sha256"], f"SHA-256 drift on {rel}"
        assert length == meta["bytes_lf"], f"Byte-length drift on {rel}"


def test_constellation_core_pin_verbatim() -> None:
    pin = json.loads((REPO_ROOT / "artifacts" / "constellation_core_pin.json").read_text(encoding="utf-8"))
    assert pin["version"] == "1.2.0"
    assert pin["excluded_from_tier1_denominator"] is True
    assert pin["verbatim_unmodified"] is True
    vpath = REPO_ROOT / pin["vendored_path"]
    raw = vpath.read_bytes()
    assert len(raw) == pin["byte_length"] == 146088
    assert hashlib.sha256(raw).hexdigest() == pin["sha256"]
    assert pin["sha256"] == "73ce6f76c2aa3388f3e88e86c69326afa222774b70e73c58a69a6f279854d42d"


def test_golden_vectors_structure_and_sha256_sidecar() -> None:
    gv_path = REPO_ROOT / "artifacts" / "golden_vectors.json"
    sidecar = (REPO_ROOT / "artifacts" / "golden_vectors.json.sha256").read_text(encoding="utf-8").strip()
    expected_sha = sidecar.split()[0]
    assert hashlib.sha256(gv_path.read_bytes()).hexdigest() == expected_sha

    data = json.loads(gv_path.read_text(encoding="utf-8"))
    assert data["total_vectors"] == 144
    assert data["vectors_per_invariant"] == 12
    assert data["invariant_count"] == 12
    assert len(data["vectors"]) == 144

    counts: dict[str, list[bool]] = {}
    for row in data["vectors"]:
        counts.setdefault(row["invariant"], []).append(bool(row["expected"]))
    assert sorted(counts.keys()) == [f"L{i:02d}" for i in range(1, 13)]
    for inv, vals in counts.items():
        assert len(vals) == 12, f"{inv} count mismatch"
        assert sum(vals) == 6, f"{inv} accept count must be 6"
        assert sum(not v for v in vals) == 6, f"{inv} reject count must be 6"


def test_parity_report_144_of_144_zero_sanitizer_errors() -> None:
    rep = json.loads((REPO_ROOT / "artifacts" / "parity_report.json").read_text(encoding="utf-8"))
    assert rep["total_vectors"] == 144
    assert rep["passed"] == 144
    assert rep["failed"] == 0
    assert rep["asan_errors"] == 0
    assert rep["ubsan_errors"] == 0
    assert rep["zero_day_auto_embargo_triggered"] is False
    assert float(rep["pearson_r"]) == 1.0
    assert rep["mismatches"] == []
    assert len(rep["invariants"]) == 12
    for i in range(1, 13):
        inv = f"L{i:02d}"
        assert rep["invariants"][inv]["passed"] == 12
        assert rep["invariants"][inv]["total"] == 12
        assert rep["invariants"][inv]["execution_mode"].startswith("live_")


def test_cve_reintro_spec_patches_git_apply_and_receipt() -> None:
    spec = json.loads((REPO_ROOT / "artifacts" / "cve_reintro_spec.json").read_text(encoding="utf-8"))
    assert spec["schema_version"] == "1.0.0"
    assert spec["upstream_commit"] == "5ceda6dfc410503d493fb303e9ddb72e0b4ef6f5"
    assert len(spec["cases"]) == 12

    up_dir = REPO_ROOT / spec["patch_cwd"]
    for idx, case in enumerate(spec["cases"], start=1):
        inv = f"L{idx:02d}"
        assert case["case_id"] == inv
        patch_path = REPO_ROOT / case["patch"]
        assert patch_path.is_file()
        raw = patch_path.read_bytes()
        assert b"\r\n" not in raw
        assert hashlib.sha256(raw).hexdigest() == case["patch_sha256"]
        chk = subprocess.run(
            ["git", "apply", "--check", "--ignore-whitespace", str(patch_path)],
            cwd=str(up_dir),
            capture_output=True,
            text=True,
            check=False,
        )
        assert chk.returncode == 0, f"git apply --check failed for {inv}: {chk.stderr}"

    rc_rec = json.loads((REPO_ROOT / "artifacts" / "rc_cve_reintro_receipt.json").read_text(encoding="utf-8"))
    assert rc_rec["ok"] is True
    assert rc_rec["passed"] is True
    assert rc_rec["verdict"] == "PASS_ALL_BUGS_CAUGHT"
    assert rc_rec["repo_root"] == "."
    assert rc_rec["total_cases"] == 12
    assert rc_rec["passed_cases"] == 12
    assert rc_rec["failed_cases"] == 0
    assert rc_rec["live_repo_unchanged"] is True
    assert [c["case_id"] for c in rc_rec["cases"]] == [f"L{i:02d}" for i in range(1, 13)]
    for c in rc_rec["cases"]:
        assert c["passed"] is True
        assert c["verdict"] == "PASS_BUG_CAUGHT"
        assert c["exit_code"] != 0
        assert len(c["matched_tokens"]) >= 1

    rep = json.loads((REPO_ROOT / "artifacts" / "cve_reintro_report.json").read_text(encoding="utf-8"))
    assert rep["ok"] is True
    assert rep["verdict"] == "PASS_ALL_BUGS_CAUGHT"
    assert rep["bugs_caught"] == 12
    assert rep["bugs_total"] == 12


def test_dual_tcb_boundary_and_hard_negatives() -> None:
    rep, packet = scan_trust_boundary(REPO_ROOT, max_unverified_ratio=0.02)
    assert rep["ok"] is True, f"TCB violations: {rep['violations']}"
    assert rep["verdict"] == "PASS_TRUST_BOUNDARY"
    assert rep["anti_goodhart_vendor_excluded"] is True
    assert rep["beta_audit"] < 0.02
    assert len(packet.encode("utf-8")) <= 8192

    c = rep["counts"]
    assert c["lean_forbidden_loc"] == 0
    assert c["c_cpp_boundary_loc"] == 0
    assert c["py_boundary_loc"] == 0
    assert c["vendored_canon_loc"] > 1000
    assert (
        c["boundary_loc"] + c["tier2_model_loc"] + c["disjoint_proof_lean_loc"] + c["safe_host_loc"]
        == c["project_owned_loc"]
    )
    assert c["project_owned_loc"] + c["vendored_canon_loc"] == c["full_repo_loc"]

    st = run_hard_negative_self_tests(REPO_ROOT)
    assert st["ok"] is True, f"Self-test failed: {st}"
    assert st["checks"]["anti_goodhart_vendor_excluded"]["ok"] is True
    assert st["checks"]["FAIL_SILENT_PASS_MIRAGE"]["ok"] is True


def test_verify_axioms_pins_zero_choice_and_zero_sorry() -> None:
    ax_text = (REPO_ROOT / "lean" / "VerifyAxioms.lean").read_text(encoding="utf-8")
    guard_lines = [ln for ln in ax_text.splitlines() if ln.strip().startswith("/-- info:")]
    assert len(guard_lines) == 89
    for ln in guard_lines:
        assert "Classical.choice" not in ln
        assert "Quot.sound" not in ln
        assert "sorryAx" not in ln
        assert "ofReduceBool" not in ln

    gguf_src = (REPO_ROOT / "lean" / "LlamaCppCodeCert" / "Proofs" / "GgufByteSec.lean").read_text(encoding="utf-8")
    tens_src = (
        REPO_ROOT / "lean" / "LlamaCppCodeCert" / "Proofs" / "TensorAbstractEqSat.lean"
    ).read_text(encoding="utf-8")
    gguf_pub = set(re.findall(r"(?m)^theorem\s+([A-Za-z0-9_']+)", gguf_src))
    tens_pub = set(re.findall(r"(?m)^theorem\s+([A-Za-z0-9_']+)", tens_src))

    split: dict[str, list[int]] = {"gguf": [0, 0], "tens": [0, 0], "bi": [0, 0]}
    for ln in guard_lines:
        m = re.match(r"^/-- info: '([^']+)' (.+) -/$", ln.strip())
        assert m is not None, f"Unexpected VerifyAxioms line: {ln}"
        name, status = m.group(1), m.group(2)
        is_zero = "does not depend on any axioms" in status
        is_propext = "[propext]" in status
        assert is_zero ^ is_propext, f"Unexpected axiom status for {name}: {status}"
        bucket = 0 if is_zero else 1
        if ".BugInjection." in name:
            split["bi"][bucket] += 1
        else:
            short = name.rsplit(".", 1)[-1]
            if short in gguf_pub:
                split["gguf"][bucket] += 1
            elif short in tens_pub:
                split["tens"][bucket] += 1
            else:
                raise AssertionError(f"Unclassified VerifyAxioms theorem: {name}")

    assert tuple(split["gguf"]) == (9, 11)
    assert tuple(split["tens"]) == (3, 18)
    assert tuple(split["bi"]) == (47, 1)
    assert sum(v[0] for v in split.values()) == 59
    assert sum(v[1] for v in split.values()) == 30

    report_md = (REPO_ROOT / "docs" / "REPORT.md").read_text(encoding="utf-8")
    assert "`9` zero-axiom `[]`, `11` `[propext]`" in report_md
    assert "`3` zero-axiom `[]`, `18` `[propext]`" in report_md
    assert "`47` zero-axiom `[]`, `1` `[propext]`" in report_md


def test_neg_controls_exist_and_verify_all_report_passing() -> None:
    neg_files = sorted((REPO_ROOT / "neg").glob("Neg_L*.lean"))
    assert [p.name for p in neg_files] == [f"Neg_L{i:02d}.lean" for i in range(1, 13)]

    rep_path = REPO_ROOT / "artifacts" / "verify_all_report.json"
    assert rep_path.is_file(), "Run `python comparator/verify_all.py --strict` first"
    rep = json.loads(rep_path.read_text(encoding="utf-8"))
    assert rep["ok"] is True
    assert rep["verdict"] == "PASS_ALL_VERIFIED"
    assert "elapsed_sec" not in rep
    assert "elapsed_sec" not in rep["lean"]
    assert "elapsed_sec" not in rep["wsl_cpp20_asan_ubsan"]
    assert rep["lean"]["neg_controls_total"] == 12
    assert rep["lean"]["neg_controls_rejected"] == 12
    assert rep["hard_negatives"]["ok"] is True
    assert rep["hard_negatives"]["total"] >= 10


def test_lf_bom_and_zero_host_path_pii_hygiene() -> None:
    crlf: list[str] = []
    bom: list[str] = []
    leaks: list[str] = []
    for root, dirs, filenames in os.walk(REPO_ROOT):
        dirs[:] = sorted(d for d in dirs if d not in SKIP_DIRS)
        for fn in sorted(filenames):
            p = Path(root) / fn
            if p.suffix.lower() not in TEXT_EXTS and fn not in {".gitignore", ".gitattributes", "lean-toolchain"}:
                continue
            rel = p.relative_to(REPO_ROOT).as_posix()
            raw = p.read_bytes()
            if raw.startswith(b"\xef\xbb\xbf"):
                bom.append(rel)
            if b"\r\n" in raw:
                crlf.append(rel)
            txt = raw.decode("utf-8", errors="replace")
            if HOST_LEAK_RE.search(txt):
                leaks.append(rel)
    assert bom == [], f"UTF-8 BOM detected in: {bom}"
    assert crlf == [], f"CRLF line endings detected in: {crlf}"
    assert leaks == [], f"Host-path or username leak detected in: {leaks}"


def test_metadata_docs_ux_and_palomar_consistency() -> None:
    for rel in [
        "LICENSE",
        "LICENSE-DATA-CC0",
        "LICENSE-DOCS-CC-BY-4.0",
        "SECURITY.md",
        "CITATION.cff",
        "codemeta.json",
        ".zenodo.json",
        "formalization.yaml",
        "comparator.json",
        "comparator/llama_cpp_codecert.json",
        "comparator/README.md",
        "docs/TRUSTED_BASE.md",
        "docs/REPORT.md",
        "assets/hero-light.svg",
        "assets/hero-dark.svg",
        "README.md",
        "llms.txt",
        "AGENTS.md",
        ".github/workflows/ci.yml",
    ]:
        assert (REPO_ROOT / rel).is_file(), f"Missing archival/UX file: {rel}"

    readme_bytes = (REPO_ROOT / "README.md").read_bytes()
    llms_bytes = (REPO_ROOT / "llms.txt").read_bytes()
    agents_bytes = (REPO_ROOT / "AGENTS.md").read_bytes()
    assert len(readme_bytes) <= 8192, f"README.md exceeds 8192 B: {len(readme_bytes)}"
    assert len(llms_bytes) <= 2560, f"llms.txt exceeds 2560 B: {len(llms_bytes)}"
    assert len(agents_bytes) <= 2048, f"AGENTS.md exceeds 2048 B: {len(agents_bytes)}"

    sec_txt = (REPO_ROOT / "SECURITY.md").read_text(encoding="utf-8")
    assert "third_party/" not in sec_txt
    assert "ggml-org/llama.cpp" in sec_txt

    cm = json.loads((REPO_ROOT / "codemeta.json").read_text(encoding="utf-8"))
    zn = json.loads((REPO_ROOT / ".zenodo.json").read_text(encoding="utf-8"))
    assert cm["datePublished"] == cm["dateModified"] == zn["publication_date"]
    assert zn["license"] == "MIT"
    assert zn["creators"][0]["orcid"] == "0009-0007-1081-324X"
    assert "affiliation" not in zn["creators"][0]

    comp = json.loads((REPO_ROOT / "comparator.json").read_text(encoding="utf-8"))
    sub_comp = json.loads((REPO_ROOT / "comparator" / "llama_cpp_codecert.json").read_text(encoding="utf-8"))
    assert comp["theorem_names"] == sub_comp["theorem_names"]
    assert len(comp["theorem_names"]) == 39
    assert comp["lake_dir"] == "lean"
    assert comp["paranoid_kernel_receipt"]["lean_check_level"] == "KERNEL_PARANOID"
    assert len(comp["paranoid_kernel_receipt"]["kernels_passed"]) == 5

    tcb, _ = scan_trust_boundary(REPO_ROOT, max_unverified_ratio=0.02)
    pct_str = f"{tcb['beta_audit_percent']:.4f}%"
    proj_loc_str = f"{tcb['counts']['project_owned_loc']:,}"
    for doc_rel in ("README.md", "docs/TRUSTED_BASE.md", "docs/REPORT.md"):
        doc_txt = (REPO_ROOT / doc_rel).read_text(encoding="utf-8")
        assert "144" in doc_txt, f"{doc_rel} missing 144 parity vectors"
        assert pct_str in doc_txt, f"{doc_rel} missing live Tier-1 TCB {pct_str}"
        assert proj_loc_str in doc_txt, f"{doc_rel} missing live project LOC {proj_loc_str}"
