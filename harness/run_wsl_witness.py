#!/usr/bin/env python3
"""Cross-platform launcher for harness/build_and_run_wsl.sh (WSL2 on Windows, native on Linux)."""

from __future__ import annotations

import argparse
import os
import platform
import subprocess
import sys


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="run_wsl_witness.py")
    parser.add_argument("--mode", default="cve-witness", choices=["parity", "cve-witness", "both"])
    parser.add_argument("--invariant", default="")
    parser.add_argument("--vectors", default="artifacts/golden_vectors.json")
    parser.add_argument("--report", default="artifacts/parity_report.json")
    parser.add_argument("--upstream-dir", default="third_party/llama.cpp")
    parser.add_argument("--no-cache", action="store_true")
    parser.add_argument("--cleanup-cache", action="store_true")
    args = parser.parse_args(argv)

    build_dir = f"/tmp/llamacpp_cc_run_{os.getpid()}"
    sh_args = [
        "bash",
        "harness/build_and_run_wsl.sh",
        "--upstream-dir",
        args.upstream_dir,
        "--build-dir",
        build_dir,
        "--clean-build-dir",
        "--mode",
        args.mode,
    ]
    if args.mode == "cve-witness":
        if not args.invariant:
            sys.stderr.write("ERROR: --invariant required in cve-witness mode\n")
            return 2
        sh_args.extend(["--invariant", args.invariant])
    else:
        sh_args.extend(["--vectors", args.vectors, "--report", args.report])
    if args.no_cache:
        sh_args.append("--no-cache")
    if args.cleanup_cache:
        sh_args.append("--cleanup-cache")

    if platform.system() == "Windows":
        cmd = ["wsl", "-d", "Ubuntu", "--", *sh_args]
    else:
        cmd = sh_args

    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["HIPPO_TELEMETRY"] = "0"
    env["CONNECTOME_DISABLE_LEDGER"] = "1"
    env["ELAN_NO_UPDATE"] = "1"
    env["PYTHONUTF8"] = "1"

    proc = subprocess.run(cmd, env=env, check=False)
    return int(proc.returncode)


if __name__ == "__main__":
    raise SystemExit(main())
