# Security & Responsible Disclosure Policy (`LlamaCppCodeCert`)

> **Audit Status:** **`NO UNPATCHED UPSTREAM DEFECTS DISCOVERED`** (`zero_day_auto_embargo_triggered: false`). All `12` security invariants (`L01`–`L12`) hold on unmodified `ggml-org/llama.cpp@5ceda6dfc410503d493fb303e9ddb72e0b4ef6f5`, passing `144 / 144` C11+C++20 ASan+UBSan differential parity vectors (`0` ASan errors, `0` UBSan errors) and `12 / 12` clean unmodified witnesses (`SAFE_REJECTED:L01..L12`).

## Defensive-Only Verification Posture

- **No Exploit Payloads:** This repository verifies defensive parser, tensor-shape, quantization, RPC-framing, vocabulary, and memory-mapping guards in `ggml-org/llama.cpp` (`5ceda6d`, MIT). All `12` unified diffs in `patches/cve_reintro_L01.diff`..`patches/cve_reintro_L12.diff` revert **already-present upstream guards** inside isolated disposable `TemporaryDirectory()` sandboxes strictly to prove non-vacuity of the Lean 4.37.0 specifications and C++20 ASan+UBSan witness harness.
- **Zero-Day Auto-Embargo Latch:** Both `harness/llama_cpp_parity_oracle.cpp` and `comparator/verify_all.py` enforce a fail-closed zero-day latch (`zero_day_auto_embargo_triggered`). Had any unmodified upstream `5ceda6d` run triggered an ASan/UBSan crash or unpatched invariant violation, publication would have halted automatically under private embargo until upstream remediation concluded.
- **No Machine-Local or Untracked Links:** All references in this policy point strictly to canonical upstream URLs; read-only local clones are excluded from version control and never linked from tracked documentation.

## Upstream `ggml-org/llama.cpp` Disclosure Policy (Verbatim Summary)

Per `ggml-org/llama.cpp`'s upstream `SECURITY.md` at pinned commit `5ceda6dfc410503d493fb303e9ddb72e0b4ef6f5`:

> **Important Upstream Notice:** *"The private security disclosure program is disabled until further notice. Please submit patches with fixes directly to the repo as public PRs. Emails will be ignored."*

Upstream `SECURITY.md` further specifies:

- **Upstream Repository:** https://github.com/ggml-org/llama.cpp
- **Upstream Security Policy:** https://github.com/ggml-org/llama.cpp/blob/5ceda6dfc410503d493fb303e9ddb72e0b4ef6f5/SECURITY.md
- **Historical Advisory Portal (when enabled by upstream):** https://github.com/ggml-org/llama.cpp/security/advisories/new
- **Upstream Covered Topics:** `src/**/*`, `ggml/**/*`, `gguf-py/**/*`, and `tools/server/*` (excluding `ui/apps/chat`, experimental features, features not recommended for untrusted environments such as router/MCP, and general Denial-of-Service bugs evaluated case-by-case).
- **Upstream Untrusted-Network Guidance:** Upstream explicitly advises against exposing `ggml-rpc-server` or `llama-server` directly to untrusted networks and recommends sandboxing untrusted GGUF model execution.
- **Upstream AI-Assistance Policy:** AI tools are permitted only in an assistive capacity; reports written exclusively by autonomous AI agents without genuine research effort or a working proof-of-concept are not accepted.

## Reporting Issues in `LlamaCppCodeCert`

To report a soundness issue, model-vs-implementation discrepancy, or verification defect in `LlamaCppCodeCert` itself:

- **Researcher Contact:** Jordan D. Endres (`jdendres93@gmail.com`, ORCID `https://orcid.org/0009-0007-1081-324X`, Independent Researcher, Madison, WI).
- **Non-Affiliation:** `LlamaCppCodeCert` is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to `ggml-org`, Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.
