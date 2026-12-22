import LlamaCppCodeCert
open LlamaCppCodeCert.Spec.Gguf
open LlamaCppCodeCert.BugInjection.L04
-- Negative control L04: falsely claiming patched GGUF pad guard accepts SIZE_MAX wraparound
theorem neg_l04_false_align_pad_accept :
    ggufAlignPadAccept attackWitness = true := by
  decide
