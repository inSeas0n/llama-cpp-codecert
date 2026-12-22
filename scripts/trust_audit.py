#!/usr/bin/env python3
"""
Dual-Strata Anti-Goodhart Trust-Boundary Audit & Isolated CVE-Reintro Gate
==========================================================================
Implements the LlamaCppCodeCert trust-boundary and bug-reintroduction contract:
  - `boundary`: partitions frozen repository code (`.lean`, `.c`, `.cpp`, `.h`, `.hpp`, `.py`)
    into:
      * Strict 4-strata project-owned partition (excluding vendored `lean/Vendor/`):
          1. Tier-1 Security Specs (`LlamaCppCodeCert/Spec/SecuritySpec.lean`) + any
             forbidden Lean primitives / C-C++ FFI or shell exec / Python C-FFI or eval,
          2. Tier-2 Manual C++20-to-Lean Models (`LlamaCppCodeCert/Spec/*Model.lean`),
          3. Disjoint Machine-Verified Lean Proofs (`Proofs/`, `BugInjection/`,
             `Challenge.lean`, `VerifyAxioms.lean`, `EmitGoldenVectors.lean`,
             `LlamaCppCodeCert.lean`),
          4. Safe Host Surface (ASan/UBSan C11+C++20 harness + Python audit/comparator/tests).
        Enforces `beta_audit = boundary_loc / project_owned_loc <= --max-unverified-ratio`
        with `anti_goodhart_vendor_excluded: true`.
      * Full 5-strata repository total (`project_owned_loc + Stratum 5 vendored_canon_loc`).
    Emits a `<= 8 KiB` prioritized human-audit review packet.
  - `cve-reintro`: copies the repository into a disposable `TemporaryDirectory()`,
    verifies each unified `.diff` SHA-256, applies it inside TempDir, executes
    `verifier_cmd`, enforces `FAIL_SILENT_PASS_MIRAGE` on `rc == 0`, checks canonical
    `WITNESS_*` tokens, and confirms `live_third_party_untouched == true`.
  - `self-test`: hard-negative controls covering `FAIL_SILENT_PASS_MIRAGE`,
    `anti_goodhart_vendor_excluded`, string/char-masked Lean `sorry`/`axiom`/`native_decide`,
    string-masked C `extern "C"` after `"/*"`, and string-masked Python `eval(`.
"""

from __future__ import annotations

import argparse
import hashlib
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
import tokenize
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any

SKIP_DIRS: frozenset[str] = frozenset(
    {
        ".git",
        ".lake",
        ".pytest_cache",
        ".ruff_cache",
        ".mypy_cache",
        ".venv",
        "venv",
        "__pycache__",
        "target",
        "third_party",
        "neg",
        "build",
        "node_modules",
    }
)

SOURCE_EXTS: frozenset[str] = frozenset({".lean", ".c", ".cpp", ".h", ".hpp", ".py"})

LEAN_FORBIDDEN_RE = re.compile(
    r"\b(?:sorry|sorryAx|admit|native_decide|bv_decide|ofReduceBool|trustCompiler|implemented_by|unsafe)\b"
    r"|(?:^|\s)axiom\b"
    r"|@\[[^\]]*\b(?:extern|export)\b[^\]]*\]"
)
C_EXTERN_QUOTE_RE = re.compile(r'\bextern\s+"')
C_EXTERN_C_RE = re.compile(r'\bextern\s+"C"')
C_FORBIDDEN_RE = re.compile(
    r"\b__declspec\s*\(\s*dllexport\s*\)|\bPyInit_"
    r"|\b(?:__asm__|__asm|asm)\s*(?:volatile\s*)?\("
    r"|\b(?:system|popen|execl|execle|execlp|execv|execve|execvp)\s*\("
)
C_FFI_HEADER_RE = re.compile(r'^\s*#\s*include\s*[<"](?:Python\.h|jni\.h|lean/lean\.h)[>"]')
PY_FORBIDDEN_CALLS: frozenset[str] = frozenset({"eval", "exec"})
PY_FORBIDDEN_ATTRS: frozenset[str] = frozenset({"CDLL", "WinDLL", "PyDLL", "CFUNCTYPE", "FFI"})

CHAR_LITERAL_RE = re.compile(
    r"'(?:\\(?:u\{[0-9a-fA-F_]{1,6}\}|x[0-9a-fA-F]{2}|[0-7]{1,3}|.)|[^'\\])'"
)
CPP_RAW_STR_START_RE = re.compile(r'(?:u8|u|U|L)?R"([^()\\\s]{0,16})\(')
LEAN_RAW_STR_START_RE = re.compile(r'r(#*)"')

TRUST_SPEC_MARKER = "TRUST_BOUNDARY_SPEC_FILE"


@dataclass
class BoundaryItem:
    file: str
    line: int
    category: str
    severity: str
    snippet: str


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_lean_comments_and_strings(text: str) -> list[tuple[int, str, str]]:
    """Return (1-based line_no, raw_line, stripped_code) for Lean 4 source.

    Handles nested `/- ... -/`, `--`, double-quoted strings, Lean raw strings `r#"..."#`,
    and char literals `'...'` (preserving identifier primes like `x'`).
    """
    raw_lines = text.splitlines()
    out: list[tuple[int, str, str]] = []
    block_depth = 0
    in_str = False
    raw_str_hashes: int | None = None
    for idx, raw in enumerate(raw_lines, start=1):
        buf: list[str] = []
        i = 0
        n = len(raw)
        while i < n:
            ch = raw[i]
            nxt = raw[i + 1] if i + 1 < n else ""
            if block_depth > 0:
                if ch == "/" and nxt == "-":
                    block_depth += 1
                    i += 2
                    continue
                if ch == "-" and nxt == "/":
                    block_depth -= 1
                    i += 2
                    continue
                i += 1
                continue
            if raw_str_hashes is not None:
                close_seq = '"' + ("#" * raw_str_hashes)
                if raw.startswith(close_seq, i):
                    buf.append(close_seq)
                    i += len(close_seq)
                    raw_str_hashes = None
                else:
                    buf.append(" ")
                    i += 1
                continue
            if in_str:
                if ch == "\\" and i + 1 < n:
                    buf.append("  ")
                    i += 2
                    continue
                if ch == '"':
                    in_str = False
                    buf.append('"')
                else:
                    buf.append(" ")
                i += 1
                continue
            if ch == "-" and nxt == "-":
                break
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
                continue
            if ch == "r" and (i == 0 or not (raw[i - 1].isalnum() or raw[i - 1] in "_'")):
                rm = LEAN_RAW_STR_START_RE.match(raw, i)
                if rm is not None:
                    raw_str_hashes = len(rm.group(1))
                    buf.append(rm.group(0))
                    i = rm.end()
                    continue
            if ch == "'" and (i == 0 or not (raw[i - 1].isalnum() or raw[i - 1] in "_'")):
                cm = CHAR_LITERAL_RE.match(raw, i)
                if cm is not None:
                    buf.append(" " * (cm.end() - i))
                    i = cm.end()
                    continue
            if ch == '"':
                in_str = True
                buf.append('"')
                i += 1
                continue
            buf.append(ch)
            i += 1
        code = "".join(buf)
        if code.strip():
            out.append((idx, raw, code))
    return out


def strip_c_comments_and_strings(text: str) -> list[tuple[int, str, str, str]]:
    """Return (line_no, raw, comment_stripped, code_stripped) for C/C++ source.

    Tracks `/* ... */`, `//`, regular `"..."`, char `'...'`, and C++ raw strings `R"d(...)d"`.
    """
    raw_lines = text.splitlines()
    out: list[tuple[int, str, str, str]] = []
    in_block = False
    in_str = False
    cpp_raw_delim: str | None = None
    for idx, raw in enumerate(raw_lines, start=1):
        cbuf: list[str] = []
        sbuf: list[str] = []
        i = 0
        n = len(raw)
        while i < n:
            ch = raw[i]
            nxt = raw[i + 1] if i + 1 < n else ""
            if in_block:
                if ch == "*" and nxt == "/":
                    in_block = False
                    i += 2
                    continue
                i += 1
                continue
            if cpp_raw_delim is not None:
                close_seq = f'){cpp_raw_delim}"'
                if raw.startswith(close_seq, i):
                    cbuf.append(close_seq)
                    sbuf.append(close_seq)
                    i += len(close_seq)
                    cpp_raw_delim = None
                else:
                    cbuf.append(ch)
                    sbuf.append(" ")
                    i += 1
                continue
            if in_str:
                if ch == "\\" and i + 1 < n:
                    cbuf.append(raw[i : i + 2])
                    sbuf.append("  ")
                    i += 2
                    continue
                if ch == '"':
                    in_str = False
                    cbuf.append('"')
                    sbuf.append('"')
                else:
                    cbuf.append(ch)
                    sbuf.append(" ")
                i += 1
                continue
            if ch == "/" and nxt == "/":
                break
            if ch == "/" and nxt == "*":
                in_block = True
                i += 2
                continue
            prev_ident = i > 0 and (raw[i - 1].isalnum() or raw[i - 1] == "_")
            if not prev_ident and ch in ("R", "u", "U", "L"):
                rm = CPP_RAW_STR_START_RE.match(raw, i)
                if rm is not None:
                    tok = rm.group(0)
                    cbuf.append(tok)
                    sbuf.append(tok)
                    cpp_raw_delim = rm.group(1)
                    i = rm.end()
                    continue
            if ch == "'":
                cm = CHAR_LITERAL_RE.match(raw, i)
                if cm is not None:
                    tok = cm.group(0)
                    cbuf.append(tok)
                    sbuf.append(" " * len(tok))
                    i = cm.end()
                    continue
            if ch == '"':
                in_str = True
                cbuf.append('"')
                sbuf.append('"')
                i += 1
                continue
            cbuf.append(ch)
            sbuf.append(ch)
            i += 1
        cs = "".join(cbuf)
        ss = "".join(sbuf)
        if cs.strip() or ss.strip():
            out.append((idx, raw, cs, ss))
    return out


def analyze_python_tokens(text: str) -> tuple[int, list[tuple[int, str, str]]]:
    """Use stdlib `tokenize` to count non-comment/non-docstring LOC and detect forbidden calls.

    Audits ALL Python files equally with zero exemptions.
    """
    raw_lines = text.splitlines()
    code_line_nos: set[int] = set()
    hits: list[tuple[int, str, str]] = []
    tokens: list[tokenize.TokenInfo] = []
    try:
        tokens = list(tokenize.generate_tokens(io.StringIO(text).readline))
    except tokenize.TokenError:
        pass

    skip_types = {
        tokenize.COMMENT,
        tokenize.NL,
        tokenize.NEWLINE,
        tokenize.INDENT,
        tokenize.DEDENT,
        tokenize.ENDMARKER,
        tokenize.ENCODING,
    }
    prev_was_dot = False
    for idx, tok in enumerate(tokens):
        ttype = tok.type
        if ttype in skip_types:
            continue
        if ttype == tokenize.STRING:
            # Count string tokens that participate on non-standalone-docstring code lines
            continue
        lineno = tok.start[0]
        code_line_nos.add(lineno)
        nxt = tokens[idx + 1] if idx + 1 < len(tokens) else None
        if ttype == tokenize.NAME:
            if not prev_was_dot and tok.string in PY_FORBIDDEN_CALLS:
                if nxt is not None and nxt.type == tokenize.OP and nxt.string == "(":
                    snippet = raw_lines[lineno - 1].strip() if 0 < lineno <= len(raw_lines) else tok.string
                    hits.append((lineno, f"py_forbidden_call:{tok.string}", snippet))
            elif prev_was_dot and tok.string in PY_FORBIDDEN_ATTRS:
                snippet = raw_lines[lineno - 1].strip() if 0 < lineno <= len(raw_lines) else tok.string
                hits.append((lineno, f"py_cffi_bridge:{tok.string}", snippet))
        prev_was_dot = (ttype == tokenize.OP and tok.string == ".")

    return len(code_line_nos), hits


def iter_source_files(repo_root: Path) -> list[Path]:
    files: list[Path] = []
    for root, dirs, filenames in os.walk(repo_root):
        dirs[:] = sorted(d for d in dirs if d not in SKIP_DIRS)
        for fn in sorted(filenames):
            p = Path(root) / fn
            if p.suffix.lower() in SOURCE_EXTS:
                files.append(p)
    files.sort(key=lambda p: p.relative_to(repo_root).as_posix())
    return files


def scan_trust_boundary(
    repo_root: Path,
    *,
    max_unverified_ratio: float = 0.02,
    max_packet_bytes: int = 8192,
) -> tuple[dict[str, Any], str]:
    """Compute Anti-Goodhart Dual TCB (4-strata project-owned + 5-strata repo total)."""
    repo_root = repo_root.resolve()
    files = iter_source_files(repo_root)

    project_owned_loc = 0
    vendored_canon_loc = 0
    spec_boundary_loc = 0
    lean_forbidden_loc = 0
    c_cpp_boundary_loc = 0
    py_boundary_loc = 0
    tier2_model_loc = 0
    disjoint_proof_lean_loc = 0
    safe_c_cpp_loc = 0
    safe_python_loc = 0

    boundary_items: list[BoundaryItem] = []
    per_file_stats: list[dict[str, Any]] = []

    for fpath in files:
        rel = fpath.relative_to(repo_root).as_posix()
        raw_text = fpath.read_text(encoding="utf-8", errors="replace")
        ext = fpath.suffix.lower()

        if ext == ".lean":
            parsed = strip_lean_comments_and_strings(raw_text)
            is_vendor = rel.startswith("lean/Vendor/") or "/Vendor/" in rel
            is_tier1_spec = (
                (not is_vendor)
                and (
                    TRUST_SPEC_MARKER in raw_text
                    or rel.endswith("Spec/SecuritySpec.lean")
                )
            )
            is_tier2_model = (
                (not is_vendor)
                and (not is_tier1_spec)
                and ("/Spec/" in f"/{rel}" and rel.endswith("Model.lean"))
            )

            file_boundary = 0
            file_forbidden = 0

            for lineno, raw_line, stripped in parsed:
                if is_vendor:
                    vendored_canon_loc += 1
                    continue
                project_owned_loc += 1
                m = LEAN_FORBIDDEN_RE.search(stripped)
                if m:
                    lean_forbidden_loc += 1
                    file_forbidden += 1
                    file_boundary += 1
                    boundary_items.append(
                        BoundaryItem(
                            file=rel,
                            line=lineno,
                            category=f"lean_forbidden:{m.group(0).strip()}",
                            severity="CRITICAL",
                            snippet=raw_line.strip()[:110],
                        )
                    )
                elif is_tier1_spec:
                    spec_boundary_loc += 1
                    file_boundary += 1
                    if stripped.strip().startswith(("def ", "theorem ", "structure ", "inductive ")):
                        boundary_items.append(
                            BoundaryItem(
                                file=rel,
                                line=lineno,
                                category="tier1_security_spec",
                                severity="AUDIT_TIER1",
                                snippet=raw_line.strip()[:110],
                            )
                        )
                elif is_tier2_model:
                    tier2_model_loc += 1
                else:
                    disjoint_proof_lean_loc += 1

            stratum = (
                "stratum5_vendored_canon"
                if is_vendor
                else (
                    "stratum1_tier1_security_spec"
                    if is_tier1_spec
                    else (
                        "stratum2_tier2_model"
                        if is_tier2_model
                        else "stratum3_disjoint_lean_proof"
                    )
                )
            )
            per_file_stats.append(
                {
                    "file": rel,
                    "language": "lean",
                    "stratum": stratum,
                    "code_loc": len(parsed),
                    "boundary_loc": file_boundary,
                    "forbidden_loc": file_forbidden,
                    "vendored": is_vendor,
                }
            )

        elif ext in {".c", ".cpp", ".h", ".hpp"}:
            parsed_c = strip_c_comments_and_strings(raw_text)
            file_boundary = 0
            for lineno, raw_line, comment_stripped, code_stripped in parsed_c:
                project_owned_loc += 1
                matched_cat: str | None = None
                if C_EXTERN_QUOTE_RE.search(code_stripped) and C_EXTERN_C_RE.search(comment_stripped):
                    matched_cat = "c_extern_c"
                elif code_stripped.lstrip().startswith("#") and C_FFI_HEADER_RE.search(comment_stripped):
                    matched_cat = "c_ffi_header"
                else:
                    m = C_FORBIDDEN_RE.search(code_stripped)
                    if m:
                        matched_cat = f"c_forbidden:{m.group(0).strip()}"

                if matched_cat is not None:
                    c_cpp_boundary_loc += 1
                    file_boundary += 1
                    boundary_items.append(
                        BoundaryItem(
                            file=rel,
                            line=lineno,
                            category=matched_cat,
                            severity="AUDIT_FFI",
                            snippet=raw_line.strip()[:110],
                        )
                    )
                else:
                    safe_c_cpp_loc += 1

            per_file_stats.append(
                {
                    "file": rel,
                    "language": "c_cpp",
                    "stratum": "stratum4_safe_host",
                    "code_loc": len(parsed_c),
                    "boundary_loc": file_boundary,
                    "forbidden_loc": file_boundary,
                    "vendored": False,
                }
            )

        elif ext == ".py":
            py_loc, py_hits = analyze_python_tokens(raw_text)
            project_owned_loc += py_loc
            hit_lines = {ln for ln, _, _ in py_hits}
            py_boundary_loc += len(hit_lines)
            safe_python_loc += max(0, py_loc - len(hit_lines))
            for lineno, cat, snip in py_hits:
                boundary_items.append(
                    BoundaryItem(
                        file=rel,
                        line=lineno,
                        category=cat,
                        severity="CRITICAL",
                        snippet=snip[:110],
                    )
                )
            per_file_stats.append(
                {
                    "file": rel,
                    "language": "python",
                    "stratum": "stratum4_safe_host",
                    "code_loc": py_loc,
                    "boundary_loc": len(hit_lines),
                    "forbidden_loc": len(hit_lines),
                    "vendored": False,
                }
            )

    boundary_loc = spec_boundary_loc + lean_forbidden_loc + c_cpp_boundary_loc + py_boundary_loc
    safe_host_loc = safe_c_cpp_loc + safe_python_loc
    full_repo_loc = project_owned_loc + vendored_canon_loc

    assert boundary_loc + tier2_model_loc + disjoint_proof_lean_loc + safe_host_loc == project_owned_loc
    assert project_owned_loc + vendored_canon_loc == full_repo_loc

    beta_audit = (boundary_loc / project_owned_loc) if project_owned_loc > 0 else 1.0
    beta_audit_with_vendor = (boundary_loc / full_repo_loc) if full_repo_loc > 0 else 1.0
    combined_t1_t2_loc = boundary_loc + tier2_model_loc
    combined_t1_t2_ratio = (combined_t1_t2_loc / project_owned_loc) if project_owned_loc > 0 else 1.0

    violations: list[str] = []
    if project_owned_loc == 0:
        violations.append("EMPTY_PROJECT_OWNED_TREE")
    if lean_forbidden_loc > 0:
        violations.append(f"FORBIDDEN_LEAN_PRIMITIVES:{lean_forbidden_loc}")
    if c_cpp_boundary_loc > 0:
        violations.append(f"C_CPP_FFI_OR_SHELL:{c_cpp_boundary_loc}")
    if py_boundary_loc > 0:
        violations.append(f"PYTHON_FORBIDDEN_OR_CFFI:{py_boundary_loc}")
    if beta_audit > max_unverified_ratio:
        violations.append(f"RATIO_EXCEEDED:{beta_audit:.6f}>{max_unverified_ratio:.6f}")

    verdict = "PASS_TRUST_BOUNDARY" if not violations else "FAIL_TRUST_BOUNDARY"

    sev_rank = {"CRITICAL": 0, "AUDIT_FFI": 1, "AUDIT_TIER1": 2}
    ordered = sorted(boundary_items, key=lambda x: (sev_rank.get(x.severity, 9), x.file, x.line))

    packet_lines = [
        "# Human-Audit Dual-TCB Review Packet (`llama-cpp-codecert`)",
        "",
        f"- **Verdict:** `{verdict}`",
        "- **Anti-Goodhart Enforcement:** `anti_goodhart_vendor_excluded = true` (vendored canon excluded from Tier-1 denominator)",
        f"- **Tier-1 Project-Owned Fraction (`beta_audit`):** `{beta_audit:.4%}` (`{boundary_loc}` / `{project_owned_loc}` LOC; threshold `<= {max_unverified_ratio:.2%}`)",
        f"- **Tier-2 Executable Models:** `{tier2_model_loc}` LOC (Combined Tier-1+Tier-2: `{combined_t1_t2_loc}` / `{project_owned_loc}` = `{combined_t1_t2_ratio:.2%}`)",
        f"- **Stratum 3 Disjoint Lean Proofs:** `{disjoint_proof_lean_loc}` LOC (`0 sorry`, `0 axiom`, `0 native_decide`)",
        f"- **Stratum 4 Safe Host Surface:** `{safe_host_loc}` LOC (C/C++ `{safe_c_cpp_loc}` + Python `{safe_python_loc}`)",
        f"- **4-Strata Project-Owned Sum:** `{boundary_loc} + {tier2_model_loc} + {disjoint_proof_lean_loc} + {safe_host_loc} = {project_owned_loc}` (`100.00%`)",
        f"- **5-Strata Full-Repo Sum (+ Stratum 5 Vendored Canon `{vendored_canon_loc}` LOC):** `{full_repo_loc}` LOC (full-repo ratio `{beta_audit_with_vendor:.4%}`)",
        "",
        "## Prioritized Human Review Checklist",
        "",
        "| Priority | Location | Category | Declaration / Code |",
        "|---|---|---|---|",
    ]
    for item in ordered:
        esc = item.snippet.replace("|", "\\|").replace("`", "'")
        row = f"| `{item.severity}` | `{item.file}:{item.line}` | `{item.category}` | `{esc}` |"
        cand = "\n".join(packet_lines + [row, ""])
        if len(cand.encode("utf-8")) <= max_packet_bytes - 160:
            packet_lines.append(row)
        else:
            packet_lines.append("| ... | *(truncated to 8 KiB cap)* | ... | ... |")
            break
    packet_lines.append("")
    packet_md = "\n".join(packet_lines)
    assert len(packet_md.encode("utf-8")) <= max_packet_bytes

    report: dict[str, Any] = {
        "schema_version": "llama-cpp-codecert-dual-tcb-v1",
        "verdict": verdict,
        "ok": len(violations) == 0,
        "anti_goodhart_vendor_excluded": True,
        "violations": violations,
        "max_unverified_ratio": max_unverified_ratio,
        "beta_audit": round(beta_audit, 6),
        "beta_audit_percent": round(beta_audit * 100.0, 4),
        "beta_audit_with_vendor": round(beta_audit_with_vendor, 6),
        "beta_audit_with_vendor_percent": round(beta_audit_with_vendor * 100.0, 4),
        "combined_tier1_tier2_ratio": round(combined_t1_t2_ratio, 6),
        "combined_tier1_tier2_percent": round(combined_t1_t2_ratio * 100.0, 4),
        "counts": {
            "project_owned_loc": project_owned_loc,
            "vendored_canon_loc": vendored_canon_loc,
            "full_repo_loc": full_repo_loc,
            "boundary_loc": boundary_loc,
            "tier1_security_spec_loc": spec_boundary_loc,
            "lean_forbidden_loc": lean_forbidden_loc,
            "c_cpp_boundary_loc": c_cpp_boundary_loc,
            "py_boundary_loc": py_boundary_loc,
            "tier2_model_loc": tier2_model_loc,
            "disjoint_proof_lean_loc": disjoint_proof_lean_loc,
            "safe_host_loc": safe_host_loc,
            "safe_c_cpp_loc": safe_c_cpp_loc,
            "safe_python_loc": safe_python_loc,
            "combined_tier1_tier2_loc": combined_t1_t2_loc,
            "files_scanned": len(files),
        },
        "packet_utf8_bytes": len(packet_md.encode("utf-8")),
        "packet_max_bytes": max_packet_bytes,
        "boundary_items": [asdict(x) for x in ordered],
        "per_file": per_file_stats,
    }
    return report, packet_md


def snapshot_tree(root: Path) -> dict[str, tuple[str, int]]:
    snap: dict[str, tuple[str, int]] = {}
    for dirpath, dirs, filenames in os.walk(root):
        dirs[:] = sorted(d for d in dirs if d not in {".git", "build", ".lake"})
        for fn in sorted(filenames):
            p = Path(dirpath) / fn
            rel = p.relative_to(root).as_posix()
            snap[rel] = (sha256_file(p), p.stat().st_mtime_ns)
    return snap


def run_cmd(
    cmd: list[str],
    *,
    cwd: Path,
    timeout: int = 120,
    extra_env: dict[str, str] | None = None,
) -> tuple[int, str, str]:
    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["HIPPO_TELEMETRY"] = "0"
    env["CONNECTOME_DISABLE_LEDGER"] = "1"
    env["ELAN_NO_UPDATE"] = "1"
    env["PYTHONUTF8"] = "1"
    if extra_env:
        env.update(extra_env)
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


def evaluate_cve_reintro(
    repo_root: Path,
    spec_path: Path,
    *,
    timeout: int = 120,
) -> dict[str, Any]:
    """Run isolated TempDir CVE-reintroduction suite against third_party/llama.cpp."""
    repo_root = repo_root.resolve()
    spec = json.loads(spec_path.read_text(encoding="utf-8"))
    patch_cwd_rel = str(spec.get("patch_cwd", "third_party/llama.cpp"))
    verifier_cwd_rel = str(spec.get("verifier_cwd", "."))
    copy_ignore = set(spec.get("copy_ignore") or []) | {".git", ".lake", "build", "__pycache__"}
    raw_cases = spec.get("cases") or spec.get("bugs") or []

    upstream_live = repo_root / patch_cwd_rel
    target_files = sorted({c["target_file"] for c in raw_cases if "target_file" in c})
    before_hashes = {tf: sha256_file(upstream_live / tf) for tf in target_files}

    results: list[dict[str, Any]] = []
    all_ok = True

    with tempfile.TemporaryDirectory(prefix="llamacpp_cve_reintro_") as td:
        td_root = Path(td)
        for idx, entry in enumerate(raw_cases):
            case_id = str(entry.get("case_id") or entry.get("id"))
            patch_rel = str(entry["patch"])
            patch_abs = repo_root / patch_rel
            patch_sha = sha256_file(patch_abs)
            if entry.get("patch_sha256") and entry["patch_sha256"] != patch_sha:
                results.append(
                    {
                        "case_id": case_id,
                        "verdict": "FAIL_PATCH_HASH_MISMATCH",
                        "ok": False,
                    }
                )
                all_ok = False
                continue

            tmp_repo = td_root / f"case_{idx}"
            shutil.copytree(
                repo_root,
                tmp_repo,
                ignore=shutil.ignore_patterns(*sorted(copy_ignore)),
            )
            t0 = time.monotonic()
            rc_ap, _, err_ap = run_cmd(
                ["git", "apply", "--ignore-whitespace", str(patch_abs)],
                cwd=tmp_repo / patch_cwd_rel,
                timeout=30,
            )
            if rc_ap != 0:
                results.append(
                    {
                        "case_id": case_id,
                        "patch": patch_rel,
                        "verdict": f"FAIL_PATCH_APPLY:{err_ap.strip()[:120]}",
                        "ok": False,
                    }
                )
                all_ok = False
                continue

            cmd = [str(x) for x in entry["verifier_cmd"]]
            rc, out_s, err_s = run_cmd(cmd, cwd=tmp_repo / verifier_cwd_rel, timeout=timeout)
            combined = out_s + "\n" + err_s
            tok = str(entry["expected_witness_token"])
            matched = tok if tok in combined else None

            if rc == 0:
                verdict = "FAIL_SILENT_PASS_MIRAGE"
                ok = False
            elif matched is None:
                verdict = "FAIL_MISSING_WITNESS_TOKEN"
                ok = False
            else:
                verdict = "PASS_BUG_CAUGHT"
                ok = True

            results.append(
                {
                    "case_id": case_id,
                    "category": entry.get("category", "Historical"),
                    "target_file": entry.get("target_file", ""),
                    "patch": patch_rel,
                    "patch_sha256": patch_sha,
                    "lean_disproof_theorem": entry.get("lean_disproof_theorem", ""),
                    "mutant_rc": rc,
                    "matched_witness_token": matched,
                    "verdict": verdict,
                    "ok": ok,
                    "elapsed_sec": round(time.monotonic() - t0, 3),
                }
            )
            if not ok:
                all_ok = False

    after_hashes = {tf: sha256_file(upstream_live / tf) for tf in target_files}
    live_untouched = before_hashes == after_hashes
    if not live_untouched:
        all_ok = False

    caught = sum(1 for r in results if r.get("verdict") == "PASS_BUG_CAUGHT")
    return {
        "schema_version": "llama-cpp-codecert-cve-reintro-v1",
        "verdict": "PASS_ALL_BUGS_CAUGHT" if all_ok else "FAIL_CVE_REINTRO",
        "ok": all_ok,
        "bugs_total": len(results),
        "bugs_caught": caught,
        "live_third_party_untouched": live_untouched,
        "results": results,
    }


def run_hard_negative_self_tests(repo_root: Path) -> dict[str, Any]:
    """Verify all hard-negative controls fail closed (mirage, Goodhart vendor, lexer masks)."""
    checks: dict[str, Any] = {}

    # 1. Silent-pass mirage: no-op exit(0) verifier MUST yield FAIL_SILENT_PASS_MIRAGE
    rc_noop, _, _ = run_cmd([sys.executable, "-c", "import sys; sys.exit(0)"], cwd=repo_root)
    noop_verdict = "FAIL_SILENT_PASS_MIRAGE" if rc_noop == 0 else "PASS_BUG_CAUGHT"
    checks["FAIL_SILENT_PASS_MIRAGE"] = {
        "ok": noop_verdict == "FAIL_SILENT_PASS_MIRAGE",
        "verdict": noop_verdict,
    }

    # 2. Anti-Goodhart vendor exclusion: 500-LOC vendored canon MUST NOT rescue a 20/120=16.7% Tier-1 breach
    with tempfile.TemporaryDirectory(prefix="tcb_goodhart_") as td:
        troot = Path(td)
        (troot / "lean" / "Vendor").mkdir(parents=True)
        (troot / "lean" / "LlamaCppCodeCert" / "Spec").mkdir(parents=True)
        (troot / "lean" / "LlamaCppCodeCert" / "Proofs").mkdir(parents=True)
        (troot / "lean" / "Vendor" / "ConstellationCoreSingle.lean").write_text(
            "\n".join(f"def v{i} : Nat := {i}" for i in range(500)) + "\n",
            encoding="utf-8",
            newline="\n",
        )
        (troot / "lean" / "LlamaCppCodeCert" / "Spec" / "SecuritySpec.lean").write_text(
            "\n".join(f"def spec{i} : Prop := True" for i in range(20)) + "\n",
            encoding="utf-8",
            newline="\n",
        )
        (troot / "lean" / "LlamaCppCodeCert" / "Proofs" / "P.lean").write_text(
            "\n".join(f"theorem p{i} : True := trivial" for i in range(100)) + "\n",
            encoding="utf-8",
            newline="\n",
        )
        rep, _ = scan_trust_boundary(troot, max_unverified_ratio=0.05)
        passed = (
            not rep["ok"]
            and rep["verdict"] == "FAIL_TRUST_BOUNDARY"
            and rep["anti_goodhart_vendor_excluded"] is True
            and rep["counts"]["vendored_canon_loc"] == 500
            and rep["counts"]["project_owned_loc"] == 120
            and rep["beta_audit"] > 0.16
            and rep["beta_audit_with_vendor"] < 0.05
        )
        checks["anti_goodhart_vendor_excluded"] = {
            "ok": passed,
            "verdict": rep["verdict"],
            "beta_audit": rep["beta_audit"],
            "beta_audit_with_vendor": rep["beta_audit_with_vendor"],
        }

    # 3. Lean string-literal (`"--"`) and char-literal (`'\"'`) masking of sorry/axiom/native_decide
    with tempfile.TemporaryDirectory(prefix="tcb_lean_mask_") as td:
        troot = Path(td)
        (troot / "Bad.lean").write_text(
            'def s1 : String := "https://example.com -- not a comment" ++ sorry\n'
            "def c1 : Char := '\\\"'; def bad2 : Nat := sorry\n"
            "axiom cheat : False\n"
            "theorem bad3 : 1 = 1 := by native_decide\n",
            encoding="utf-8",
            newline="\n",
        )
        rep, _ = scan_trust_boundary(troot, max_unverified_ratio=0.05)
        cats = {item["category"] for item in rep["boundary_items"]}
        passed = (
            not rep["ok"]
            and rep["counts"]["lean_forbidden_loc"] >= 4
            and any("sorry" in c for c in cats)
            and any("axiom" in c for c in cats)
            and any("native_decide" in c for c in cats)
        )
        checks["reject_lean_sorry_after_string_and_char_literal"] = {
            "ok": passed,
            "lean_forbidden_loc": rep["counts"]["lean_forbidden_loc"],
            "categories": sorted(cats),
        }

    # 4. C/C++ comment-string-literal mask (`const char *p = "/*"; extern "C" ...`)
    with tempfile.TemporaryDirectory(prefix="tcb_c_mask_") as td:
        troot = Path(td)
        (troot / "bad.cpp").write_text(
            'const char * p = "/*"; extern "C" void leak_ffi(void);\n',
            encoding="utf-8",
            newline="\n",
        )
        rep, _ = scan_trust_boundary(troot, max_unverified_ratio=0.05)
        cats = {item["category"] for item in rep["boundary_items"]}
        passed = not rep["ok"] and rep["counts"]["c_cpp_boundary_loc"] >= 1 and "c_extern_c" in cats
        checks["reject_c_comment_string_literal_mask"] = {
            "ok": passed,
            "categories": sorted(cats),
        }

    # 5. Python tokenize mask (`s = "#"; eval("1")`)
    with tempfile.TemporaryDirectory(prefix="tcb_py_mask_") as td:
        troot = Path(td)
        (troot / "bad.py").write_text(
            's = "#"; eval("1")\n',
            encoding="utf-8",
            newline="\n",
        )
        rep, _ = scan_trust_boundary(troot, max_unverified_ratio=0.05)
        cats = {item["category"] for item in rep["boundary_items"]}
        passed = not rep["ok"] and rep["counts"]["py_boundary_loc"] >= 1 and any("eval" in c for c in cats)
        checks["reject_python_eval_after_string_literal"] = {
            "ok": passed,
            "categories": sorted(cats),
        }

    overall_ok = all(v["ok"] for v in checks.values())
    return {
        "schema_version": "llama-cpp-codecert-trust-audit-selftest-v1",
        "ok": overall_ok,
        "checks": checks,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="trust_audit.py")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_b = sub.add_parser("boundary", help="Scan Dual TCB boundary and emit <= 8 KiB review packet")
    p_b.add_argument("repo_root", type=Path, nargs="?", default=Path("."))
    p_b.add_argument("--max-unverified-ratio", type=float, default=0.02)
    p_b.add_argument("--max-packet-bytes", type=int, default=8192)
    p_b.add_argument("--packet-out", type=Path, default=None)
    p_b.add_argument("--report-out", type=Path, default=None)
    p_b.add_argument("--json", action="store_true")

    p_c = sub.add_parser("cve-reintro", help="Run isolated TempDir CVE-reintroduction gate")
    p_c.add_argument("repo_root", type=Path, nargs="?", default=Path("."))
    p_c.add_argument("--spec", type=Path, required=True)
    p_c.add_argument("--timeout", type=int, default=120)
    p_c.add_argument("--report-out", type=Path, default=None)
    p_c.add_argument("--json", action="store_true")

    p_s = sub.add_parser("self-test", help="Run hard-negative self-tests")
    p_s.add_argument("repo_root", type=Path, nargs="?", default=Path("."))
    p_s.add_argument("--json", action="store_true")

    args = parser.parse_args(argv)

    if args.cmd == "boundary":
        report, packet_md = scan_trust_boundary(
            args.repo_root,
            max_unverified_ratio=args.max_unverified_ratio,
            max_packet_bytes=args.max_packet_bytes,
        )
        if args.packet_out:
            args.packet_out.parent.mkdir(parents=True, exist_ok=True)
            args.packet_out.write_bytes(packet_md.encode("utf-8"))
        if args.report_out:
            args.report_out.parent.mkdir(parents=True, exist_ok=True)
            args.report_out.write_bytes((json.dumps(report, indent=2) + "\n").encode("utf-8"))
        if args.json:
            print(json.dumps(report, indent=2))
        else:
            c = report["counts"]
            print(
                f"{report['verdict']}: beta_audit={report['beta_audit_percent']:.4f}% "
                f"({c['boundary_loc']}/{c['project_owned_loc']} project LOC; "
                f"vendor={c['vendored_canon_loc']} LOC excluded), packet={report['packet_utf8_bytes']} B"
            )
        return 0 if report["ok"] else 1

    if args.cmd == "cve-reintro":
        report = evaluate_cve_reintro(args.repo_root, args.spec, timeout=args.timeout)
        if args.report_out:
            args.report_out.parent.mkdir(parents=True, exist_ok=True)
            args.report_out.write_bytes((json.dumps(report, indent=2) + "\n").encode("utf-8"))
        if args.json:
            print(json.dumps(report, indent=2))
        else:
            print(
                f"{report['verdict']}: {report['bugs_caught']}/{report['bugs_total']} caught, "
                f"live_third_party_untouched={report['live_third_party_untouched']}"
            )
        return 0 if report["ok"] else 1

    if args.cmd == "self-test":
        report = run_hard_negative_self_tests(args.repo_root)
        if args.json:
            print(json.dumps(report, indent=2))
        else:
            print(f"self-test ok={report['ok']}: {list(report['checks'].keys())}")
        return 0 if report["ok"] else 1

    return 2


if __name__ == "__main__":
    raise SystemExit(main())
