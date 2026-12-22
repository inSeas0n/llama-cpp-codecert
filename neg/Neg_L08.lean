import LlamaCppCodeCert
open LlamaCppCodeCert.Spec.Gguf
open LlamaCppCodeCert.BugInjection.L08
-- Negative control L08: falsely claiming patched GGUF tensor span check accepts OOB data offset
theorem neg_l08_false_span_accept :
    tensorSpanAccept attackWitness = true := by
  decide
