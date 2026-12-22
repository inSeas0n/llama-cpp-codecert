import LlamaCppCodeCert
open LlamaCppCodeCert.Spec.RpcLoader
open LlamaCppCodeCert.BugInjection.L10
-- Negative control L10: falsely claiming patched GGML-RPC graph check accepts client-pointer custom op
theorem neg_l10_false_rpc_graph_accept :
    rpcGraphDagAccept attackWitness = true := by
  decide
