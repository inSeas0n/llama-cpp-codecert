<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="LlamaCppCodeCert v1.0.0: Pure-Init Lean 4.37.0 and C++20 ASan/UBSan Formal Verification Suite for ggml-org/llama.cpp" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification & Silicon](https://jordanendres.com/systems) · Related: [`constellation-core`](https://doi.org/10.5281/zenodo.25448872) · [`valkey-codecert`](https://doi.org/10.5281/zenodo.25482274) · [Agent Index](llms.txt) · [Security Policy](SECURITY.md)
<!-- fleet:constellation:end -->

# LlamaCppCodeCert: Pure-Init Lean 4.37.0 & C++20 ASan/UBSan Formal Verification Suite for `ggml-org/llama.cpp`

[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0%20Pure--Init-1A73E8)](lean/lean-toolchain)
[![Palomar 5/5](https://img.shields.io/badge/Palomar-5%2F5%20Kernels-0D7A44)](comparator.json)
[![C++20 Parity](https://img.shields.io/badge/C%2B%2B20%20ASan%2BUBSan-144%2F144%20(r%3D1.0)-7C3AED)](artifacts/parity_report.json)
[![Dual TCB](https://img.shields.io/badge/Tier--1%20Dual%20TCB-0.4343%25-C5221F)](docs/TRUSTED_BASE.md)
[![License](https://img.shields.io/badge/License-MIT%20%7C%20CC0%20%7C%20CC--BY--4.0-465366)](LICENSE)

Pure-`Init` Lean `4.37.0` (`0` Mathlib, `0 sorry`, `0 native_decide`) real-code formal verification
and non-vacuity disproof campaign targeting **`ggml-org/llama.cpp`** (pinned read-only at clean
upstream commit `5ceda6dfc410503d493fb303e9ddb72e0b4ef6f5`, `MIT`). As the first **C++20**
Hexa-Lingual T2 campaign and the first downstream consumer of **`ConstellationCore v1.2.0`**
Pillar 6 (`ByteSec`) and Pillar 7 (`AbstractEqSat`), it proves twelve memory-safety and
integer-overflow invariants (`L01`–`L12`) and bridges them directly to live compiled C11/C++20 code
under Clang ASan+UBSan (`zero_day_auto_embargo_triggered = false`).

## Key Verified Results

| Gate | Measured Result | Artifact / Command |
|---|---|---|
| **Lean 4.37.0 Dual-Pillar Tower (`lean/`)** | **58 / 58** Lake jobs (`24` modules: `23` project + `1` vendored `ConstellationCore v1.2.0`), **89** project public theorems (`59 []`, `30 [propext]`, `0` choice/`Quot.sound`/`sorryAx`) + **130** canon = **219** total | `cd lean && lake build` · [`lean/VerifyAxioms.lean`](lean/VerifyAxioms.lean) |
| **Palomar `Challenge.lean` 5-Kernel Replay** | **5 / 5 kernels** (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`), **32** anonymous `example`s, **39** `#guard_msgs` pins (`19 []`, `20 [propext]`) | [`comparator.json`](comparator.json) · [`lean/Challenge.lean`](lean/Challenge.lean) |
| **Live C11+C++20 ASan+UBSan Parity** | **144 / 144** Lean-emitted vectors (`12 × 12`, `r = 1.0`, `0` mismatches, `0` ASan/UBSan errors) + **12 / 12** unmodified `SAFE_REJECTED` witnesses (`sizeof(gguf_tensor_info) = 344`) | [`artifacts/parity_report.json`](artifacts/parity_report.json) · [`harness/build_and_run_wsl.sh`](harness/build_and_run_wsl.sh) |
| **`BugInjection/` & Isolated CVE-Reintro** | **12 / 12** constructive disproofs (`0 sorry`) + **12 / 12 `PASS_BUG_CAUGHT`** in isolated `TemporaryDirectory()` (`live_repo_unchanged = true`; live UBSan crash `L05`, live ASan crash `L11`, `10/10` `VULN_ACCEPTED`) | [`artifacts/rc_cve_reintro_receipt.json`](artifacts/rc_cve_reintro_receipt.json) · [`patches/cve_reintro_L01.diff`](patches/cve_reintro_L01.diff) |
| **Anti-Goodhart Dual TCB (`35` Code Files)** | **Tier-1:** `27` LOC (**`0.4343%`** `<= 2.00%` of `6,217` project LOC; `3,121 B` packet) · **Tier-2:** `357` LOC (`6.1766%` combined) · **Proofs:** `2,340` LOC · **Safe Host:** `3,493` LOC · **Vendor (`2,625` LOC):** excluded (`8,842` full-repo, `0.3054%`) | [`docs/TRUSTED_BASE.md`](docs/TRUSTED_BASE.md) · [`artifacts/trust_boundary_report.json`](artifacts/trust_boundary_report.json) |
| **Negative & Hard-Negative Controls** | **12 / 12** `neg/Neg_L01..L12.lean` kernel rejections (`rc = 1`); **12 / 12** hard-negative checks (`anti_goodhart_vendor_excluded`, `FAIL_SILENT_PASS_MIRAGE`, lexer masks, pins) | [`comparator/verify_all.py`](comparator/verify_all.py) · [`docs/REPORT.md`](docs/REPORT.md) |

## `12 / 12` Invariant & Guard-Reversion Registry (`L01`–`L12`)

| ID | Pillar | Guard Site (`llama.cpp@5ceda6d`) | Tier-1 Predicate | Canonical `WITNESS_*` Token (`12/12` Caught) |
| :---: | :---: | :--- | :--- | :--- |
| `L01` | `P6` | `ggml/src/gguf.cpp:508` | `ggufHeaderSafe` | `WITNESS_L01_GGUF_HEADER_NTENSORS_OVERFLOW` |
| `L02` | `P6` | `ggml/src/gguf.cpp:334` | `ggufStrSafe` | `WITNESS_L02_GGUF_STR_OOB_REMAIN` |
| `L03` | `P6` | `ggml/src/gguf.cpp:295` | `ggufArraySafe` | `WITNESS_L03_GGUF_ARRAY_OOB_REMAIN` |
| `L04` | `P7` | `ggml/src/gguf.cpp:801` | `ggufAlignPadSafe` | `WITNESS_L04_GGUF_PAD_WRAPAROUND` |
| `L05` | `P7` | `ggml/src/gguf.cpp:697` | `tensorShapeSafe` | `WITNESS_L05_TENSOR_SHAPE_INT64_OVERFLOW` (UBSan) |
| `L06` | `P7` | `ggml/src/gguf.cpp:745` | `tensorStrideBytesSafe` | `WITNESS_L06_TENSOR_STRIDE_NBYTES_OVERFLOW` |
| `L07` | `P7` | `ggml/src/gguf.cpp:736` | `quantBlockSafe` | `WITNESS_L07_QUANT_BLOCK_DIVISIBILITY` |
| `L08` | `P6` | `src/llama-model-loader.h:45` | `tensorSpanSafe` | `WITNESS_L08_TENSOR_SPAN_FILE_BOUNDS` |
| `L09` | `P6` | `ggml/src/ggml-rpc/ggml-rpc.cpp:1564` | `rpcFrameRegionSafe` | `WITNESS_L09_RPC_REGION_OOB` |
| `L10` | `P7` | `ggml/src/ggml-rpc/ggml-rpc.cpp:1600` | `rpcGraphDagSafe` | `WITNESS_L10_RPC_CLIENT_PTR_OP` |
| `L11` | `P6` | `src/llama-vocab.cpp:3176` | `vocabBoundsSafe` | `WITNESS_L11_VOCAB_SCORES_HEAP_OVERREAD` (ASan) |
| `L12` | `P7` | `src/llama-model-loader.cpp:783` | `mmapSpanAlignSafe` | `WITNESS_L12_MMAP_UNALIGNED_DATA_OFFSET` |

## Quick Local Verification (`0 B` GPU)

```powershell
# Run from the repository root (`llama-cpp-codecert/`)
$env:CUDA_VISIBLE_DEVICES = '-1'; $env:HIPPO_TELEMETRY = '0'; $env:ELAN_NO_UPDATE = '1'; $env:PYTHONUTF8 = '1'
Push-Location lean; lake build; Pop-Location
python comparator/verify_all.py --strict
python scripts/trust_audit.py boundary . --max-unverified-ratio 0.02
python scripts/trust_audit.py self-test . --json
pytest tests/ -v
agy-verify publish-audit --repos llama-cpp-codecert --check-staging-meta --paranoid --palomar-ready --pretty
```

## Attribution, Licensing & Non-Affiliation

- **Author:** Jordan D. Endres (Independent Researcher, Madison, WI · ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X) · [`jordanendres.com`](https://jordanendres.com))
- **AI Verification Assistance:** Developed with AI verification assistance from **Gemini 4 Neon xHigh**; all Lean proofs, disproofs, negative controls, C11+C++20 ASan+UBSan parity checks, isolated CVE-reintro runs, and `5/5` kernel replays were independently machine-verified.
- **Licenses:** Code: [`MIT`](LICENSE) · Data & receipts: [`CC0-1.0`](LICENSE-DATA-CC0) · Documentation: [`CC-BY-4.0`](LICENSE-DOCS-CC-BY-4.0). Upstream `ggml-org/llama.cpp` remains `MIT`.
- **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to `ggml-org`, Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio. Preprints are self-published independent technical reports; any references to Gemini or Google products denote third-party tools used or evaluated, and all trademarks belong to their respective owners.
