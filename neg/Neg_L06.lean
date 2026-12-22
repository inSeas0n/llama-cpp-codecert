import LlamaCppCodeCert
open LlamaCppCodeCert.Spec.Tensor
open LlamaCppCodeCert.BugInjection.L06
-- Negative control L06: falsely claiming patched GGML stride check accepts nbytes overflow
theorem neg_l06_false_stride_accept :
    tensorStrideBytesAccept attackWitness = true := by
  decide
