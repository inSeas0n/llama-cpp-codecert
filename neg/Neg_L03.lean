import LlamaCppCodeCert
open LlamaCppCodeCert.Spec.Gguf
open LlamaCppCodeCert.BugInjection.L03
-- Negative control L03: falsely claiming patched GGUF array reader accepts OOB element byte span
theorem neg_l03_false_array_accept :
    ggufArrayAccept attackWitness = true := by
  decide
