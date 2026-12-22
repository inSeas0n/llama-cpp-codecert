import LlamaCppCodeCert
open LlamaCppCodeCert.Spec.RpcLoader
open LlamaCppCodeCert.BugInjection.L12
-- Negative control L12: falsely claiming patched model loader accepts unaligned mmap data offset
theorem neg_l12_false_mmap_accept :
    mmapSpanAlignAccept attackWitness = true := by
  decide
