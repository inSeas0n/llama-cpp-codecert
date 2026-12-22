import LlamaCppCodeCert
open LlamaCppCodeCert.Spec.Gguf
open LlamaCppCodeCert.BugInjection.L02
-- Negative control L02: falsely claiming patched GGUF string reader accepts OOB string length
theorem neg_l02_false_str_accept :
    ggufStrAccept attackWitness = true := by
  decide
