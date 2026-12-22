import LlamaCppCodeCert
open LlamaCppCodeCert.Spec.RpcLoader
open LlamaCppCodeCert.BugInjection.L09
-- Negative control L09: falsely claiming patched GGML-RPC region check accepts OOB set_tensor write
theorem neg_l09_false_rpc_region_accept :
    rpcFrameRegionAccept attackWitness = true := by
  decide
