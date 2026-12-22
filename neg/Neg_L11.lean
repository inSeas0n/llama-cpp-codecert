import LlamaCppCodeCert
open LlamaCppCodeCert.Spec.RpcLoader
open LlamaCppCodeCert.BugInjection.L11
-- Negative control L11: falsely claiming patched vocab loader accepts truncated scores array
theorem neg_l11_false_vocab_accept :
    vocabBoundsAccept attackWitness = true := by
  decide
