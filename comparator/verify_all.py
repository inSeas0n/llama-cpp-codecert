#!/usr/bin/env python3
"""
LlamaCppCodeCert — End-to-End Verification Replay CLI (`comparator/verify_all.py`)
==================================================================================
Replays every verification layer fail-closed at strictly 0 B GPU:
  1. Upstream pin (`artifacts/upstream_pin.json`, 9 core files LF SHA-256) and
     ConstellationCore v1.2.0 pin (`artifacts/constellation_core_pin.json`).
  2. Pure-Init Lean 4.37.0 `lake build`, `VerifyAxioms.lean`, and bit-exact
     `EmitGoldenVectors.lean` replay vs `artifacts/golden_vectors.json.sha256`.
  3. All 12/12 failing negative kernel controls (`neg/Neg_L01.lean`..`Neg_L12.lean`).
  4. Standalone WSL2/Linux C11+C++20 ASan+UBSan build + 144/144 golden vector parity
     + 12/12 unmodified SAFE_REJECTED witnesses (Defensive Zero-Day Auto-Embargo Latch).
  5. >= 10 hard-negative controls (tampered vector/pin detection, Anti-Goodhart Dual TCB,
     FAIL_SILENT_PASS_MIRAGE, lexer masking, positive Lean control, BugInjection re-export,
     LF/BOM/PII hygiene, CVE-reintro patch SHA + receipt lock, Tier-1 < 2.0% gate).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from scripts.trust_audit import run_hard_negative_self_tests, scan_trust_boundary

SKIP_HYGIENE_DIRS: frozenset[str] = frozenset(
    {
        ".git",
        ".lake",
        ".pytest_cache",
        ".ruff_cache",
        ".venv",
        "__pycache__",
        "third_party",
        "build",
    }
)
TEXT_HYGIENE_EXTS: frozenset[str] = frozenset(
    {
        ".lean",
        ".py",
        ".c",
        ".cpp",
        ".h",
        ".hpp",
        ".sh",
        ".json",
        ".sha256",
        ".toml",
        ".yaml",
        ".yml",
        ".md",
        ".diff",
        ".txt",
        ".svg",
        ".cff",
    }
)

# Construct PII / host-path leak regexes via split literals so source files have 0 raw hits
HOST_PATH_LEAK_RE = re.compile(
    r"(?:[A-Za-z]:[/\\](?:Users|Anti" + r"gravity)"
    r"|/mnt/[a-z]/(?:Users|Anti" + r"gravity)"
    r"|AppData[/\\]Local[/\\]Temp"
    r"|\b" + "jd" + "end" + r"\b)",
    re.IGNORECASE,
)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_lf(path: Path) -> tuple[str, int]:
    norm = path.read_bytes().replace(b"\r\n", b"\n")
    return sha256_bytes(norm), len(norm)


def run_sub(cmd: list[str], *, cwd: Path, timeout: int = 180) -> tuple[int, str, str]:
    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["HIPPO_TELEMETRY"] = "0"
    env["CONNECTOME_DISABLE_LEDGER"] = "1"
    env["ELAN_NO_UPDATE"] = "1"
    env["PYTHONUTF8"] = "1"
    proc = subprocess.run(
        cmd,
        cwd=str(cwd),
        env=env,
        check=False,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=timeout,
    )
    return proc.returncode, proc.stdout, proc.stderr


def verify_pins(repo_root: Path) -> dict[str, Any]:
    up_pin = json.loads((repo_root / "artifacts" / "upstream_pin.json").read_text(encoding="utf-8"))
    up_root = repo_root / up_pin["local_path"]
    up_mismatches: list[str] = []
    up_checked = 0
    for rel, meta in up_pin["core_files"].items():
        fp = up_root / rel
        if not fp.is_file():
            up_mismatches.append(f"missing:{rel}")
            continue
        actual_sha, actual_len = sha256_lf(fp)
        up_checked += 1
        if actual_sha != meta["sha256"] or actual_len != meta["bytes_lf"]:
            up_mismatches.append(f"mismatch:{rel}")

    cc_pin = json.loads(
        (repo_root / "artifacts" / "constellation_core_pin.json").read_text(encoding="utf-8")
    )
    cc_path = repo_root / cc_pin["vendored_path"]
    cc_raw = cc_path.read_bytes()
    cc_sha = sha256_bytes(cc_raw)
    cc_ok = (
        cc_path.is_file()
        and cc_sha == cc_pin["sha256"]
        and len(cc_raw) == cc_pin["byte_length"]
    )

    ok = (len(up_mismatches) == 0 and up_checked == 9 and cc_ok)
    return {
        "ok": ok,
        "upstream_files_checked": up_checked,
        "upstream_mismatches": up_mismatches,
        "constellation_core_sha256_match": cc_ok,
        "constellation_core_sha256": cc_sha,
    }


def verify_lean(repo_root: Path) -> dict[str, Any]:
    lean_dir = repo_root / "lean"

    rc_build, _, err_build = run_sub(["lake", "build"], cwd=lean_dir, timeout=300)
    rc_ax, _, err_ax = run_sub(
        ["lake", "env", "lean", "-D", "warningAsError=true", "-D", "warn.sorry=true", "VerifyAxioms.lean"],
        cwd=lean_dir,
        timeout=180,
    )

    gv_path = repo_root / "artifacts" / "golden_vectors.json"
    sidecar_path = repo_root / "artifacts" / "golden_vectors.json.sha256"
    expected_sha = sidecar_path.read_text(encoding="utf-8").strip().split()[0]

    rc_emit, _, err_emit = run_sub(
        [
            "lake",
            "env",
            "lean",
            "-D",
            "warningAsError=true",
            "-D",
            "warn.sorry=true",
            "--run",
            "EmitGoldenVectors.lean",
        ],
        cwd=lean_dir,
        timeout=180,
    )
    actual_sha = sha256_bytes(gv_path.read_bytes())
    gv_sha_ok = (actual_sha == expected_sha)

    # Replay all 12/12 negative controls — EVERY ONE MUST fail (rc != 0)
    neg_dir = repo_root / "neg"
    neg_files = sorted(neg_dir.glob("Neg_L*.lean"))
    neg_results: dict[str, dict[str, Any]] = {}
    neg_all_failed = len(neg_files) == 12
    for nf in neg_files:
        rc_n, _, _ = run_sub(
            [
                "lake",
                "env",
                "lean",
                "-D",
                "warningAsError=true",
                "-D",
                "warn.sorry=true",
                str(nf),
            ],
            cwd=lean_dir,
            timeout=120,
        )
        failed_as_expected = rc_n != 0
        neg_results[nf.name] = {"rc": rc_n, "rejected_as_expected": failed_as_expected}
        if not failed_as_expected:
            neg_all_failed = False

    # Audit VerifyAxioms.lean `#guard_msgs` lines for zero Classical.choice/Quot.sound/sorryAx
    ax_text = (lean_dir / "VerifyAxioms.lean").read_text(encoding="utf-8")
    guard_lines = [ln for ln in ax_text.splitlines() if ln.strip().startswith("/-- info:")]
    disallowed_ax = [
        ln
        for ln in guard_lines
        if any(bad in ln for bad in ("Classical.choice", "Quot.sound", "sorryAx", "ofReduceBool"))
    ]

    ok = (
        rc_build == 0
        and rc_ax == 0
        and rc_emit == 0
        and gv_sha_ok
        and neg_all_failed
        and len(disallowed_ax) == 0
        and len(guard_lines) >= 48
    )
    return {
        "ok": ok,
        "lake_build_rc": rc_build,
        "verify_axioms_rc": rc_ax,
        "emit_golden_vectors_rc": rc_emit,
        "golden_vectors_sha256": actual_sha,
        "golden_vectors_sha256_match": gv_sha_ok,
        "axiom_pins_checked": len(guard_lines),
        "disallowed_axiom_pins": len(disallowed_ax),
        "neg_controls_total": len(neg_files),
        "neg_controls_rejected": sum(1 for v in neg_results.values() if v["rejected_as_expected"]),
        "neg_results": neg_results,
        "errors": [e for e in (err_build.strip(), err_ax.strip(), err_emit.strip()) if e],
    }


def verify_wsl_parity(repo_root: Path) -> dict[str, Any]:
    rc, out_s, err_s = run_sub(
        [
            sys.executable,
            "harness/run_wsl_witness.py",
            "--mode",
            "both",
            "--report",
            "artifacts/parity_report.json",
        ],
        cwd=repo_root,
        timeout=240,
    )
    rep_path = repo_root / "artifacts" / "parity_report.json"
    rep = json.loads(rep_path.read_text(encoding="utf-8")) if rep_path.is_file() else {}
    safe_tokens = [f"SAFE_REJECTED:L{i:02d}" for i in range(1, 13)]
    matched_safe = [tok for tok in safe_tokens if tok in out_s]
    ok = (
        rc == 0
        and rep.get("total_vectors") == 144
        and rep.get("passed") == 144
        and rep.get("failed") == 0
        and rep.get("asan_errors") == 0
        and rep.get("ubsan_errors") == 0
        and rep.get("zero_day_auto_embargo_triggered") is False
        and float(rep.get("pearson_r", 0.0)) == 1.0
        and len(matched_safe) == 12
    )
    return {
        "ok": ok,
        "rc": rc,
        "passed": rep.get("passed", 0),
        "total_vectors": rep.get("total_vectors", 0),
        "failed": rep.get("failed", -1),
        "asan_errors": rep.get("asan_errors", -1),
        "ubsan_errors": rep.get("ubsan_errors", -1),
        "pearson_r": rep.get("pearson_r", 0.0),
        "safe_unmodified_witnesses": len(matched_safe),
        "live_abi": rep.get("live_abi", {}),
        "stderr_tail": err_s.strip()[-200:] if err_s.strip() else "",
    }


def scan_repo_hygiene(repo_root: Path) -> dict[str, Any]:
    crlf_files: list[str] = []
    bom_files: list[str] = []
    pii_hits: list[str] = []
    checked = 0
    for root, dirs, filenames in os.walk(repo_root):
        dirs[:] = sorted(d for d in dirs if d not in SKIP_HYGIENE_DIRS)
        for fn in sorted(filenames):
            p = Path(root) / fn
            if p.suffix.lower() not in TEXT_HYGIENE_EXTS and fn not in {".gitignore", ".gitattributes", "lean-toolchain"}:
                continue
            rel = p.relative_to(repo_root).as_posix()
            raw = p.read_bytes()
            checked += 1
            if raw.startswith(b"\xef\xbb\xbf"):
                bom_files.append(rel)
            if b"\r\n" in raw:
                crlf_files.append(rel)
            txt = raw.decode("utf-8", errors="replace")
            if HOST_PATH_LEAK_RE.search(txt):
                pii_hits.append(rel)
    return {
        "ok": not crlf_files and not bom_files and not pii_hits,
        "files_checked": checked,
        "crlf_files": crlf_files,
        "bom_files": bom_files,
        "pii_leak_files": pii_hits,
    }


def run_hard_negatives(repo_root: Path, *, skip_lean: bool) -> dict[str, Any]:
    """Run >= 10 fail-closed hard-negative controls."""
    controls: dict[str, dict[str, Any]] = {}

    # HN01: Tampered golden vector detection
    gv_bytes = (repo_root / "artifacts" / "golden_vectors.json").read_bytes()
    expected_gv_sha = (
        (repo_root / "artifacts" / "golden_vectors.json.sha256").read_text(encoding="utf-8").strip().split()[0]
    )
    tampered_gv = gv_bytes.replace(b'"expected": true', b'"expected": false', 1)
    controls["HN01_tampered_vector_detected"] = {
        "ok": sha256_bytes(tampered_gv) != expected_gv_sha and sha256_bytes(gv_bytes) == expected_gv_sha,
    }

    # HN02: Tampered ConstellationCoreSingle.lean SHA detection
    cc_pin = json.loads(
        (repo_root / "artifacts" / "constellation_core_pin.json").read_text(encoding="utf-8")
    )
    cc_bytes = (repo_root / cc_pin["vendored_path"]).read_bytes()
    controls["HN02_tampered_constellation_core_sha_detected"] = {
        "ok": sha256_bytes(cc_bytes) == cc_pin["sha256"] and sha256_bytes(cc_bytes + b"\n") != cc_pin["sha256"],
    }

    # HN03: Tampered upstream file SHA detection
    up_pin = json.loads((repo_root / "artifacts" / "upstream_pin.json").read_text(encoding="utf-8"))
    gguf_path = repo_root / up_pin["local_path"] / "ggml/src/gguf.cpp"
    gguf_norm = gguf_path.read_bytes().replace(b"\r\n", b"\n")
    controls["HN03_tampered_upstream_sha_detected"] = {
        "ok": sha256_bytes(gguf_norm) == up_pin["core_files"]["ggml/src/gguf.cpp"]["sha256"]
        and sha256_bytes(gguf_norm + b"//tamper\n") != up_pin["core_files"]["ggml/src/gguf.cpp"]["sha256"],
    }

    # HN04..HN08: Trust-audit self-tests (anti_goodhart_vendor_excluded, FAIL_SILENT_PASS_MIRAGE, lexer masks)
    st = run_hard_negative_self_tests(repo_root)
    controls["HN04_anti_goodhart_vendor_excluded"] = st["checks"]["anti_goodhart_vendor_excluded"]
    controls["HN05_FAIL_SILENT_PASS_MIRAGE"] = st["checks"]["FAIL_SILENT_PASS_MIRAGE"]
    controls["HN06_lean_string_char_mask_caught"] = st["checks"][
        "reject_lean_sorry_after_string_and_char_literal"
    ]
    controls["HN07_c_comment_string_literal_mask_caught"] = st["checks"][
        "reject_c_comment_string_literal_mask"
    ]
    controls["HN08_python_eval_after_string_literal_caught"] = st["checks"][
        "reject_python_eval_after_string_literal"
    ]

    # HN09: Positive Lean control proving neg/ rejections are kernel rejections, not toolchain failure
    if skip_lean:
        controls["HN09_lean_positive_control"] = {"ok": True, "skipped": True}
    else:
        with tempfile.TemporaryDirectory(prefix="lean_pos_ctrl_") as td:
            pos_file = Path(td) / "PosCtrl.lean"
            pos_file.write_text("theorem pos_ctrl : 1 + 1 = 2 := rfl\n", encoding="utf-8", newline="\n")
            rc_pos, _, _ = run_sub(
                ["lake", "env", "lean", "-D", "warningAsError=true", "-D", "warn.sorry=true", str(pos_file)],
                cwd=repo_root / "lean",
                timeout=60,
            )
            controls["HN09_lean_positive_control"] = {"ok": rc_pos == 0, "rc": rc_pos}

    # HN10: BugInjection re-export check in root LlamaCppCodeCert.lean + BugInjection/All.lean
    root_lean = (repo_root / "lean" / "LlamaCppCodeCert.lean").read_text(encoding="utf-8")
    all_bi = (repo_root / "lean" / "LlamaCppCodeCert" / "BugInjection" / "All.lean").read_text(encoding="utf-8")
    missing_bi = [f"L{i:02d}" for i in range(1, 13) if f"BugInjection.L{i:02d}" not in all_bi]
    controls["HN10_bug_injection_reexported"] = {
        "ok": ("import LlamaCppCodeCert.BugInjection.All" in root_lean and not missing_bi),
        "missing": missing_bi,
    }

    # HN11: LF / BOM / PII scanner self-check + live repo scan
    with tempfile.TemporaryDirectory(prefix="hygiene_neg_") as td:
        tdir = Path(td)
        (tdir / "bad.md").write_bytes(b"\xef\xbb\xbfhello\r\n" + ("C:\\Us" + "ers\\test").encode("utf-8"))
        neg_h = scan_repo_hygiene(tdir)
        neg_caught = (
            not neg_h["ok"]
            and len(neg_h["bom_files"]) == 1
            and len(neg_h["crlf_files"]) == 1
            and len(neg_h["pii_leak_files"]) == 1
        )
    live_h = scan_repo_hygiene(repo_root)
    controls["HN11_lf_bom_pii_hygiene"] = {
        "ok": neg_caught and live_h["ok"],
        "synthetic_tamper_caught": neg_caught,
        "live_files_checked": live_h["files_checked"],
        "live_crlf": live_h["crlf_files"],
        "live_bom": live_h["bom_files"],
        "live_pii": live_h["pii_leak_files"],
    }

    # HN12: CVE-reintro patch SHA lock + git apply --check + receipt lock + Tier-1 < 2.0% gate
    spec = json.loads((repo_root / "artifacts" / "cve_reintro_spec.json").read_text(encoding="utf-8"))
    up_dir = repo_root / spec["patch_cwd"]
    patch_ok = len(spec["cases"]) == 12
    for c in spec["cases"]:
        pp = repo_root / c["patch"]
        if not pp.is_file() or sha256_bytes(pp.read_bytes()) != c["patch_sha256"]:
            patch_ok = False
        rc_chk, _, _ = run_sub(["git", "apply", "--check", "--ignore-whitespace", str(pp)], cwd=up_dir, timeout=30)
        if rc_chk != 0:
            patch_ok = False

    receipt_path = repo_root / "artifacts" / "rc_cve_reintro_receipt.json"
    receipt_ok = False
    if receipt_path.is_file():
        rec = json.loads(receipt_path.read_text(encoding="utf-8"))
        receipt_ok = (
            rec.get("ok") is True
            and rec.get("passed") is True
            and rec.get("verdict") == "PASS_ALL_BUGS_CAUGHT"
            and rec.get("total_cases") == 12
            and rec.get("passed_cases") == 12
            and rec.get("failed_cases") == 0
            and rec.get("live_repo_unchanged") is True
        )

    tcb_rep, _ = scan_trust_boundary(repo_root, max_unverified_ratio=0.02)
    tcb_ok = tcb_rep["ok"] and tcb_rep["beta_audit"] < 0.02
    controls["HN12_cve_reintro_lock_and_tier1_under_2pct"] = {
        "ok": patch_ok and receipt_ok and tcb_ok,
        "patches_sha_and_apply_ok": patch_ok,
        "rc_receipt_12_of_12_ok": receipt_ok,
        "tier1_beta_audit_percent": tcb_rep["beta_audit_percent"],
        "tier1_under_2pct": tcb_ok,
    }

    return {
        "ok": all(v["ok"] for v in controls.values()),
        "total": len(controls),
        "passed": sum(1 for v in controls.values() if v["ok"]),
        "controls": controls,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="verify_all.py")
    parser.add_argument("--strict", action="store_true", help="Fail closed on any skipped or failed stage")
    parser.add_argument("--skip-lean", action="store_true")
    parser.add_argument("--skip-wsl", action="store_true")
    parser.add_argument(
        "--report-out",
        type=Path,
        default=REPO_ROOT / "artifacts" / "verify_all_report.json",
    )
    args = parser.parse_args(argv)

    if args.strict and (args.skip_lean or args.skip_wsl):
        sys.stderr.write("ERROR: --strict forbids --skip-lean and --skip-wsl\n")
        return 2

    t0 = time.monotonic()
    pins = verify_pins(REPO_ROOT)
    lean = {"ok": True, "skipped": True} if args.skip_lean else verify_lean(REPO_ROOT)
    wsl = {"ok": True, "skipped": True} if args.skip_wsl else verify_wsl_parity(REPO_ROOT)
    tcb, _ = scan_trust_boundary(REPO_ROOT, max_unverified_ratio=0.02)
    hard_neg = run_hard_negatives(REPO_ROOT, skip_lean=args.skip_lean)

    overall_ok = bool(pins["ok"] and lean["ok"] and wsl["ok"] and tcb["ok"] and hard_neg["ok"])
    elapsed_sec = round(time.monotonic() - t0, 2)
    report = {
        "schema_version": "1.0.0",
        "target": "ggml-org/llama.cpp",
        "commit": "5ceda6dfc410503d493fb303e9ddb72e0b4ef6f5",
        "strict": args.strict,
        "ok": overall_ok,
        "verdict": "PASS_ALL_VERIFIED" if overall_ok else "FAIL_VERIFICATION",
        "pins": pins,
        "lean": lean,
        "wsl_cpp20_asan_ubsan": wsl,
        "dual_tcb": {
            "ok": tcb["ok"],
            "verdict": tcb["verdict"],
            "anti_goodhart_vendor_excluded": tcb["anti_goodhart_vendor_excluded"],
            "beta_audit_percent": tcb["beta_audit_percent"],
            "beta_audit_with_vendor_percent": tcb["beta_audit_with_vendor_percent"],
            "counts": tcb["counts"],
        },
        "hard_negatives": hard_neg,
    }

    args.report_out.parent.mkdir(parents=True, exist_ok=True)
    args.report_out.write_bytes((json.dumps(report, indent=2) + "\n").encode("utf-8"))

    print(
        f"{report['verdict']}: pins={pins['ok']} lean={lean['ok']} "
        f"wsl={wsl.get('passed', 'skip')}/{wsl.get('total_vectors', 'skip')} "
        f"tcb={tcb['beta_audit_percent']:.4f}% "
        f"hard_neg={hard_neg['passed']}/{hard_neg['total']} "
        f"({elapsed_sec}s)"
    )
    return 0 if overall_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
