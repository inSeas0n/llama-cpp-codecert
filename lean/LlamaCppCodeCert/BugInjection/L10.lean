/-
  LlamaCppCodeCert.BugInjection.L10 — GGML-RPC Graph Client-Pointer Op Execution Disproof
  Models reverting `ggml-rpc.cpp` L1600 (`rpc_op_has_client_pointers(node)`).
-/
import LlamaCppCodeCert.Spec.SecuritySpec
import LlamaCppCodeCert.Spec.RpcLoaderModel

namespace LlamaCppCodeCert.BugInjection.L10

open LlamaCppCodeCert.Spec
open LlamaCppCodeCert.Spec.RpcLoader

def benignWitness : RpcGraphNodeInput :=
  { id := 42, opId := 2, curIdx := 3, nTensors := 8, srcIdx := 1,
    hasBuf := true, hasData := true, hasSrc := true, isDuplicateId := false }

/-- `opId = 93` (`GGML_OP_CUSTOM`) embeds client function pointers in `op_params` (RCE/null-deref). -/
def attackWitness : RpcGraphNodeInput :=
  { id := 42, opId := ggmlOpCustom, curIdx := 3, nTensors := 8, srcIdx := 1,
    hasBuf := true, hasData := true, hasSrc := true, isDuplicateId := false }

/-- 1-guard-weakened model omitting `!rpcOpHasClientPtrs opId`. -/
def buggyRpcGraphDagAccept (inp : RpcGraphNodeInput) : Bool :=
  decide (0 < inp.id) &&
  !inp.isDuplicateId &&
  decide (inp.opId < ggmlOpCount) &&
  !(inp.hasData && !inp.hasBuf) &&
  decide (inp.curIdx < inp.nTensors) &&
  (if inp.hasSrc then decide (inp.srcIdx < inp.curIdx) else true)

theorem l10_patched_accepts_benign :
    rpcGraphDagAccept benignWitness = true := by decide

theorem l10_patched_rejects_attack :
    rpcGraphDagAccept attackWitness = false := by decide

theorem l10_buggy_accepts_attack :
    buggyRpcGraphDagAccept attackWitness = true := by decide

theorem l10_buggy_violates_spec :
    ¬ rpcGraphDagSafe attackWitness.id attackWitness.opId attackWitness.curIdx
        attackWitness.nTensors attackWitness.srcIdx (rpcOpHasClientPtrs attackWitness.opId)
        attackWitness.hasBuf attackWitness.hasData attackWitness.hasSrc
        (buggyRpcGraphDagAccept attackWitness) := by
  intro hsafe
  have hcli : rpcOpHasClientPtrs attackWitness.opId = false :=
    (hsafe l10_buggy_accepts_attack).2.2.1
  exact Bool.noConfusion ((by decide : rpcOpHasClientPtrs attackWitness.opId = true).symm.trans hcli)

end LlamaCppCodeCert.BugInjection.L10
