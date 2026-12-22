import LlamaCppCodeCert
open LlamaCppCodeCert.Spec.Tensor
open LlamaCppCodeCert.BugInjection.L07
-- Negative control L07: falsely claiming patched GGML quant check accepts unaligned Q4_K row
theorem neg_l07_false_quant_accept :
    quantBlockAccept attackWitness = true := by
  decide
