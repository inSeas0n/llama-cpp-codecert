import LlamaCppCodeCert
open LlamaCppCodeCert.Spec.Gguf
open LlamaCppCodeCert.BugInjection.L01
-- Negative control L01: falsely claiming patched GGUF header parser accepts overflowing n_tensors
theorem neg_l01_false_header_accept :
    ggufHeaderAccept attackWitness = true := by
  decide
