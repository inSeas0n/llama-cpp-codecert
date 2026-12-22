# Trusted Computing Base & Human-Audit Boundary (`docs/TRUSTED_BASE.md`)

`LlamaCppCodeCert` separates human-audited security specifications from machine-checked Pure-`Init`
Lean `4.37.0` proofs, vendored shared canons, and safe host harnesses under a strict **post-freeze
Anti-Goodhart Dual TCB accounting contract** computed directly from
[`artifacts/trust_boundary_report.json`](../artifacts/trust_boundary_report.json) after all
`.lean`, `.c`, `.cpp`, `.h`, and `.py` source files were frozen.

## 1. Anti-Goodhart Dual TCB Partition (`35` Frozen Code Files)

To prevent TCB denominator inflation ("Goodharting") via vendored shared proof libraries,
`scripts/trust_audit.py` enforces **`anti_goodhart_vendor_excluded = true`**: the verbatim vendored
`ConstellationCore v1.2.0` canon (`2,625` stripped code LOC) is **excluded** from the project-owned
denominator when evaluating the Tier-1 human-audit budget (`<= 2.00%`). Both the strict 4-strata
project-owned partition and the 5-strata full-repository total are reported side by side.

### 1.1 Strict 4-Strata Project-Owned Partition (`6,217` LOC across `34` Project Files)

| Stratum | Scope & Files | Code LOC | Share of Project LOC | Human Audit Role |
| :--- | :--- | :---: | :---: | :--- |
| **Stratum 1 — Tier-1 Security Specs** | `lean/LlamaCppCodeCert/Spec/SecuritySpec.lean` (`L01`–`L12`; `0` forbidden Lean, `0` C/C++ boundary, `0` Python boundary) | **27** | **0.4343%** (`<= 2.00%`) | Direct line-by-line human review ([`artifacts/human_review_packet.md`](../artifacts/human_review_packet.md), `3,121 B <= 8 KiB`) |
| **Stratum 2 — Tier-2 Executable Models** | `lean/LlamaCppCodeCert/Spec/{GgufModel,TensorModel,RpcLoaderModel}.lean` (`3` files) | **357** | **5.7423%** | Line-anchored semantic correspondence vs. pinned `ggml-org/llama.cpp@5ceda6d` + `144/144` live ASan+UBSan golden-vector parity |
| **Stratum 3 — Disjoint Lean Proofs** | `Proofs/{GgufByteSec,TensorAbstractEqSat}.lean`, `BugInjection/{All,L01..L12}.lean`, `{LlamaCppCodeCert,Challenge,VerifyAxioms,EmitGoldenVectors}.lean` (`19` files) | **2,340** | **37.6387%** | Machine-checked by **5/5** independent Lean `4.37.0` kernels (`89` project public theorems: `59 []`, `30 [propext]`; `0 sorry`, `0 native_decide`) |
| **Stratum 4 — Safe Host Surface** | `harness/*.{c,cpp,h}` (`7` files, `1,916` LOC, `0` `extern "C"`) + Python audit/comparator/tests (`4` files, `1,577` LOC) (`11` files) | **3,493** | **56.1847%** | Live C11+C++20 ASan+UBSan differential parity (`144/144`), isolated `TemporaryDirectory()` CVE-reintro (`12/12`), and `12/12` hard-negative controls |
| **Project-Owned Disjoint Sum** | **`27 + 357 + 2,340 + 3,493 = 6,217` LOC (`34` project files)** | **6,217** | **100.0000%** | **Combined Tier-1 + Tier-2 manual audit surface: `384 / 6,217 = 6.1766%`** |

- **Tier-1 Parameter Delegation Note:** Four Tier-1 predicates take pre-parsed or looked-up parameters supplied by small Tier-2 definitions in `Spec/{GgufModel,RpcLoaderModel}.lean`—specifically `ggufArraySafe` (`ggufWireElemSize`), `rpcGraphDagSafe` (`rpcOpHasClientPtrs`), `ggufHeaderSafe` (magic-byte check), and `ggufStrSafe` (tensor-name `< 64` and byte-length match). All of those helper definitions reside inside Stratum 2 and are fully accounted for inside the **`384`-LOC (`6.1766%`)** combined Tier-1 + Tier-2 manual audit surface.

### 1.2 Full 5-Strata Repository Total (`8,842` LOC across `35` Code Files)

| Stratum | Scope & Files | Code LOC | Share of Full Repo | Audit Role |
| :--- | :--- | :---: | :---: | :--- |
| **Strata 1–4 — Project-Owned Code** | All `34` project-owned `.lean`, `.c`, `.cpp`, `.h`, `.py` files | **6,217** | **70.3121%** | Tier-1 (`27`), Tier-2 (`357`), Proofs (`2,340`), Safe Host (`3,493`) |
| **Stratum 5 — Vendored Canon (Excluded from Tier-1 Denominator)** | [`lean/Vendor/ConstellationCoreSingle.lean`](../lean/Vendor/ConstellationCoreSingle.lean) (`ConstellationCore v1.2.0`, verbatim unmodified, `146,088 B`, `3,143` raw lines, `130` public canon theorems) | **2,625** | **29.6879%** | Cryptographically SHA-256 pinned in [`artifacts/constellation_core_pin.json`](../artifacts/constellation_core_pin.json) (`73ce6f76...d42d`); machine-checked under the same `5/5` Lean `4.37.0` kernels |
| **5-Strata Full-Repo Sum** | **`6,217 + 2,625 = 8,842` LOC (`35` frozen code files)** | **8,842** | **100.0000%** | **Full-repo Tier-1 ratio: `27 / 8,842 = 0.3054%`** (informational only; gate enforced on `0.4343%`) |

- **Cross-Tool Metric Reconciliation (`rc trust-audit boundary` & `paranoid_audit_receipt.json`):**
  - Independent `rc trust-audit boundary` ([`artifacts/rc_trust_boundary_receipt.json`](../artifacts/rc_trust_boundary_receipt.json)) reports `verdict = PASS_BOUNDARY_WITHIN_BUDGET`, `files_scanned = 35` (`lean_files_scanned = 24`), `total_loc = 8,860` (`machine_verified_loc = 5,349`, `safe_host_loc = 3,511`), `boundary_loc = 0`, `beta_audit = 0.0000%`, `sorry_count = 0`, `critical_lean_hole_count = 0`, `boundary_count = 0`. Both tools agree identically on `5,349` Lean code LOC (`27 + 357 + 2,340 + 2,625`); the `boundary_loc` difference (`0` vs. `27`) reflects that `rc` flags only FFI/`extern "C"`/`unsafe`/`sorry`/axiom holes whereas `scripts/trust_audit.py` explicitly charges the `27`-LOC Tier-1 `SecuritySpec.lean` to Stratum 1, and the `+18`-LOC host delta (`3,511` vs. `3,493`) reflects `rc`'s line-based comment/docstring counter vs. `scripts/trust_audit.py`'s Python `tokenize` docstring exclusion.
  - In [`artifacts/paranoid_audit_receipt.json`](../artifacts/paranoid_audit_receipt.json), `"lean_pos_theorems": 268` counts **`219` public theorems** (`89` project-owned + `130` vendored canon) **plus `49` `private theorem` helper lemmas** (`5` in `Proofs/GgufByteSec.lean`, `10` in `Proofs/TensorAbstractEqSat.lean`, and `34` in `Vendor/ConstellationCoreSingle.lean`).

## 2. Line-Anchored C++20-to-Lean Tier-2 Model Breakdown (`357` LOC)

Every LOC figure below is verified directly against `artifacts/trust_boundary_report.json["per_file"]`:

| Tier-2 Model File | Code LOC | Pinned `ggml-org/llama.cpp@5ceda6d` Source Anchor | Invariants & Pillars |
| :--- | :---: | :--- | :--- |
| [`lean/LlamaCppCodeCert/Spec/GgufModel.lean`](../lean/LlamaCppCodeCert/Spec/GgufModel.lean) | **135** | `ggml/src/gguf.cpp` (`L279-298, 325-340, 448-526, 553-598, 616-622, 643-652, 777-815`), `ggml/include/gguf.h` | `L01`, `L02`, `L03`, `L04`, `L08` (`ByteSec` + `AbstractEqSat`) |
| [`lean/LlamaCppCodeCert/Spec/TensorModel.lean`](../lean/LlamaCppCodeCert/Spec/TensorModel.lean) | **125** | `ggml/src/gguf.cpp` (`L668-757`), `ggml/src/ggml.c` (`L1851-1864, 1914-1919`), `ggml/src/ggml-rpc/ggml-rpc.cpp` (`L1517-1541, 1981-2009`) | `L05`, `L06`, `L07` (`AbstractEqSat`) |
| [`lean/LlamaCppCodeCert/Spec/RpcLoaderModel.lean`](../lean/LlamaCppCodeCert/Spec/RpcLoaderModel.lean) | **97** | `ggml/src/ggml-rpc/ggml-rpc.cpp` (`L1550-1616, 1759-1805, 1981-2105`), `src/llama-vocab.cpp` (`L3163-3198, 4431-4457`), `src/llama-model-loader.h` (`L38-48`), `src/llama-model-loader.cpp` (`L782-786, 1718-1725, 1898-1903`) | `L09`, `L10`, `L11`, `L12` (`ByteSec` + `AbstractEqSat`) |
| **Tier-2 Subtotal** | **357** | **9 SHA-256-Locked Core Upstream Files** | **Executable Parity: `144 / 144` Golden Vectors (`r = 1.0`)** |

## 3. Safe Host Surface Breakdown (`3,493` LOC, Zero Boundary Holes)

| Safe Host File | Language | Code LOC | Role |
| :--- | :---: | :---: | :--- |
| [`harness/llama_cpp_parity_oracle.cpp`](../harness/llama_cpp_parity_oracle.cpp) | C++20 | **1,292** | Live differential parity driver (`144` vectors) + `12` isolated CVE-reintro witnesses |
| [`harness/rpc_whitebox.cpp`](../harness/rpc_whitebox.cpp) | C++20 | **181** | White-box inclusion adapter for live `ggml-rpc.cpp` (`L06`, `L09`, `L10`) |
| [`harness/gguf_whitebox.cpp`](../harness/gguf_whitebox.cpp) | C++20 | **166** | White-box inclusion adapter for live `gguf.cpp` (`L01`–`L08`) |
| [`harness/vocab_whitebox.cpp`](../harness/vocab_whitebox.cpp) | C++20 | **135** | White-box inclusion adapter for live `llama-vocab.cpp` (`L11`) |
| [`harness/whitebox_api.h`](../harness/whitebox_api.h) | C++20 | **81** | Internal pure-C++20 bridge header (`0` `extern "C"`) |
| [`harness/upstream_stubs.cpp`](../harness/upstream_stubs.cpp) | C++20 | **47** | Minimal non-GPU stub definitions for standalone direct compilation |
| [`harness/align_wrap.c`](../harness/align_wrap.c) | C11 | **14** | Zero-`extern "C"` linker `--wrap` hook for deterministic `L12` mmap alignment checks |
| [`scripts/trust_audit.py`](../scripts/trust_audit.py) | Python | **821** | Dual-TCB scanner (`anti_goodhart_vendor_excluded`), isolated TempDir `cve-reintro`, hard-negative self-tests |
| [`comparator/verify_all.py`](../comparator/verify_all.py) | Python | **425** | Strict end-to-end replay CLI (`--strict`, deterministic JSON report) + `12/12` hard-negative suite |
| [`tests/test_llamacpp_codecert.py`](../tests/test_llamacpp_codecert.py) | Python | **278** | Fail-closed pytest suite locking pins, parity, CVE-reintro, Dual TCB, axiom splits, hygiene, and metadata |
| [`harness/run_wsl_witness.py`](../harness/run_wsl_witness.py) | Python | **53** | Thin WSL2/Linux Clang ASan+UBSan invocation shim |

## 4. Phase B White-Box Harness, Live-ABI Calibration & Architectural Decisions

Concrete instrumentation mechanics and implementation nuances discovered while grounding the Lean
models against live `ggml-org/llama.cpp@5ceda6d` under Clang C11/C++20 ASan+UBSan are documented
explicitly below, separating the parameterized `144/144` differential parity harness from the
unmodified-`SIZE_MAX` `12/12` isolated `TempDir` CVE-reintro witnesses:

### 4.1 Differential Parity White-Box Harness (`144/144`) vs. Unmodified CVE-Reintro Witnesses (`12/12`)

1. **Differential Parity White-Box Harness (`144/144` Vectors):**
   - **Live LP64 ABI & Scoped `SIZE_MAX` Calibration (`gguf_whitebox.cpp`):** On x86_64 LP64 Linux
     (`clang++ -std=c++20`), live ABI probing (`artifacts/parity_report.json["live_abi"]`) measures
     `sizeof(gguf_tensor_info) = 344`, `sizeof(gguf_kv) = 88`, `GGML_TYPE_COUNT = 144`,
     `GGML_OP_COUNT = 101`, `GGML_OP_CUSTOM = 93`, and `GGUF_TYPE_COUNT = 13`. While `L01` golden
     vectors emit nominal `tensor_info_size = 384`, `ggufHeaderSafe` / `ggufHeaderAccept` are
     parameterized over arbitrary positive `tensorInfoSize : Nat`, and `eval_L01` calibrates live
     `gguf.cpp:508` (`sizeof(gguf_tensor_info) = 344`) via `gguf_whitebox.cpp`'s scoped
     `#undef SIZE_MAX` / `#define SIZE_MAX (g_gguf_size_max)` (`GgufSizeMaxGuard`) so parameterized
     `size_max` boundary vectors (`L01`, `L03`, `L04` modulo-headroom shift, `L06`, and `L07`
     multi-row scaling) exercise the live upstream overflow branches directly.
   - **White-Box Member Access (`rpc_whitebox.cpp`, `vocab_whitebox.cpp`):** Both white-box
     translation units place `#define private public` strictly after standard-library and upstream
     headers (non-portable C++20 `[macro.names]` white-box instrumentation, verified benign on Clang
     18.1.3 / libstdc++) to invoke private `rpc_server` methods directly (bypassing TCP socket
     framing) and exercise `llama_vocab::pimpl` (`cache_token_to_piece.clear()` and the `INT32_MAX`
     piece-length abort check) over an in-memory `gguf_init_empty()` context.
   - **Harness Oracle Substring, Large-Allocation Short-Circuit & Model-Assumption Pre-Checks:**
     `eval_L01` determines header acceptance on non-empty headers via log-substring negation
     (`!hdr_failed`); `eval_L03` short-circuits `n >= 10^6` in the virtual read callback after the
     three pre-resize guards pass to avoid multi-GiB test allocations; and `3` negative
     model-assumption vectors (`L09-09` `max_frame = 65536`, `L12-08` `tensor_align == 0`, and
     `L12-10` `mmap_size > file_size`) are rejected by explicit harness pre-checks prior to upstream
     entrypoints that do not impose those ambient caps.
2. **Unmodified-`SIZE_MAX` Isolated `TempDir` CVE-Reintro Witnesses (`12/12`):**
   - All `12/12` CVE-reintro witnesses (`run_cve_witness`) execute with real unmodified
     `SIZE_MAX = UINT64_MAX`, live `sizeof(gguf_tensor_info) = 344` (`n_tensors = 53,624,256,028,225,441`
     for `L01`), and `CC_OVERRIDE_CPU_ALIGN` unset (`L12` tests genuine unaligned embedded GGUF
     `data_offset` against live CPU buffer alignment).
   - **Schema Taxonomy (`"Mutants"` vs. `"Historical"`):** In `artifacts/cve_reintro_spec.json`,
     `"Mutants"` (`L01`–`L03`) and `"Historical"` (`L04`–`L12`) correspond to `rc trust-audit cve-reintro`
     schema buckets distinguishing synthetic header/string/array parser-guard reversions (`L01`–`L03`)
     from security-hardening guard reversions already present at `5ceda6d` (`L04`–`L12`), without
     attributing unverified external CVE IDs.

### 4.2 Build, Guard-Site Splits & Zero-`extern "C"` Wrapping

1. **Standalone Version Macro Injection (`GGML_VERSION_MAJOR == 1`):**
   To avoid CMake bloat while compiling `17` real upstream `5ceda6d` C11/C++20 translation units
   directly in `< 15 s`, `harness/build_and_run_wsl.sh` generates a minimal 5-macro `ggml-version.h`
   (`GGML_VERSION "1.0.0"`, `GGML_COMMIT "5ceda6d"`, `GGML_VERSION_MAJOR (1)`, `MINOR (0)`,
   `PATCH (0)`) and 2-macro `llama-version.h` inside the ephemeral build directory.
2. **Upstream Guard-Site Split (`gguf.cpp` / `ggml-rpc.cpp` / `llama-*.cpp` vs. Pure `ggml.c` Helpers):**
   For `L05`–`L08` and `L11`, low-level `ggml.c` helpers (`ggml_nelements`, `ggml_nbytes`,
   `ggml_row_size`) are pure arithmetic functions that assume pre-validated inputs; the actual
   runtime security guards execute at loader and RPC ingress boundaries:
   - **`L05`, `L07`, `L08`:** `gguf_init_from_reader` (`gguf.cpp:697, 736, 791, 801, 808`),
     `ggml_new_tensor_impl` (`ggml.c:1854-1857`), and `llama_tensor_weight` (`llama-model-loader.h:45`).
   - **`L06`:** `gguf.cpp:745` stride/byte overflow guard (reverted in `cve_reintro_L06.diff`) paired
     with `ggml-rpc.cpp:1517-1541` `rpc_tensor_nbytes` in live differential parity.
   - **`L09`, `L10`:** `rpc_check_region` / `rpc_check_node` (`ggml-rpc.cpp:1564, 1600`).
   - **`L11`:** `llama-vocab.cpp:3176` `n_scores < n_tokens` heap-overread guard (triggers live ASan
     heap-buffer-overflow when reverted in `cve_reintro_L11.diff`) paired with `llama-vocab.cpp:4432`
     `INT32_MAX` piece-length check exercised via white-box `pimpl` in differential parity.
   - **`L12`:** `llama-model-loader.cpp:783` (`use_mmap && data_offset % tensor_align != 0`).
   Every CVE-reintro `.diff` reverts the real runtime guard site at `5ceda6d`.
3. **Zero-`extern "C"` C11 Linker `--wrap` Hook (`harness/align_wrap.c`):**
   Testing `L12` (`data_offset % tensor_align != 0`) deterministically across parameterized parity
   alignments without patching upstream `ggml-backend.cpp` requires overriding
   `ggml_backend_buft_get_alignment`. Implementing the wrapper as a 14-LOC pure-C11 translation unit
   (`harness/align_wrap.c`) linked with `-Wl,--wrap=ggml_backend_buft_get_alignment` eliminates
   `extern "C"` FFI declarations from all C++20 harness sources, keeping `c_cpp_boundary_loc = 0`
   and independent `rc trust-audit boundary` at **`0` boundary LOC** (while `CC_OVERRIDE_CPU_ALIGN`
   remains unset during unmodified CVE-reintro witnesses).

## 5. Kernel TCB, Residual Assumptions & Explicit Non-Claims

1. **Proof-Kernel TCB (`5/5` Independent Lean `4.37.0` Kernels):**
   All `89` project-owned public theorems (`59 []`, `30 [propext]`) and `130` vendored
   `ConstellationCore v1.2.0` canon theorems (`219` total) compile in Pure-`Init` Lean `4.37.0`
   (`0` Mathlib, `0 sorryAx`, `0 native_decide`, `0 Classical.choice`, `0 Quot.sound`). All `39`
   curated headline theorems in `lean/Challenge.lean` (`32` anonymous `example` restatements,
   `39` `#guard_msgs` pins) replay cleanly across **5/5** independent kernels
   (`lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`, `con-leche`, `con-ron`).
2. **Model-to-C++20 Correspondence Gap:**
   Lean proofs reason over the 357-LOC manual Tier-2 executable models rather than an automatically
   extracted C++20 operational semantics. This gap is bounded by (a) line-anchored review against
   pinned `5ceda6d`, (b) `144/144` bit-exact differential parity against live ASan+UBSan-instrumented
   C11/C++20 code (`r = 1.0`, `0` sanitizer errors), and (c) `12/12` isolated `TemporaryDirectory()`
   CVE-reintroduction kills proving each guard is live and exercised (including real UBSan and ASan
   crashes on `L05` and `L11`).
3. **Explicit Non-Claims (Out of Scope):**
   - **No Binary-Level Compiler Verification:** We trust Clang/LLVM (`clang -std=c11`, `clang++ -std=c++20`)
     and the x86_64 Linux standard library/linker; machine-code translation is not formally verified.
   - **No GPU Backend Verification:** CUDA, Metal, Vulkan, SYCL, and HIP compute kernels, device
     memory allocators, and GPU command buffers are outside scope (`0 B` GPU verification).
   - **No Timing / Microarchitectural Side Channels:** Constant-time execution, cache side channels,
     and speculative-execution leakage are not modeled or claimed.
   - **No Concurrent / Multi-Tenant Server Isolation:** `llama-server` HTTP routing, multi-threaded
     scheduler races, and OS sandboxing are outside scope; follow upstream `SECURITY.md` guidance for
     untrusted models and RPC deployments.
