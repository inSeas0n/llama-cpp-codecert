import LlamaCppCodeCert
open LlamaCppCodeCert.Spec.Tensor
open LlamaCppCodeCert.BugInjection.L05
-- Negative control L05: falsely claiming patched GGML shape check accepts int64_t dimension overflow
theorem neg_l05_false_shape_accept :
    tensorShapeAccept attackWitness = true := by
  decide
