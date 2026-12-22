/-
  LlamaCppCodeCert.BugInjection.L09 — GGML-RPC `set_tensor` / `rpc_check_region` OOB Write Disproof
  Models reverting `ggml-rpc.cpp` L1564 (`offset > nbytes || span > nbytes - offset`).
-/
import LlamaCppCodeCert.Spec.SecuritySpec
import LlamaCppCodeCert.Spec.RpcLoaderModel

namespace LlamaCppCodeCert.BugInjection.L09

open ConstellationCore.ByteSec
open LlamaCppCodeCert.Spec
open LlamaCppCodeCert.Spec.RpcLoader

def benignWitness : RpcFrameRegionInput :=
  { inputSize := 1024, hdrSize := 128, maxFrame := 65536,
    offset := 512, size := 512, nCopies := 1, stride := 0,
    tensorNbytes := 4096, tensorValid := true, sizeMax := rpcSizeMax }

/-- `offset = 4000`, `size = 512` writes past `tensorNbytes = 4096` (`4512 > 4096`, RPC OOB write). -/
def attackWitness : RpcFrameRegionInput :=
  { inputSize := 1024, hdrSize := 128, maxFrame := 65536,
    offset := 4000, size := 512, nCopies := 1, stride := 0,
    tensorNbytes := 4096, tensorValid := true, sizeMax := rpcSizeMax }

/-- 1-guard-weakened model omitting `sliceInBounds offset span tensorNbytes`. -/
def buggyRpcFrameRegionAccept (inp : RpcFrameRegionInput) : Bool :=
  let frameOk := frameBoundOk inp.inputSize inp.hdrSize inp.maxFrame
  let copiesOk := decide (0 < inp.nCopies)
  let strideOk :=
    if 1 < inp.nCopies then
      decide (inp.size ≤ inp.stride) &&
      (if 0 < inp.stride then
        decide (inp.size ≤ inp.sizeMax) &&
        decide (inp.nCopies - 1 ≤ (inp.sizeMax - inp.size) / inp.stride)
       else true)
    else
      true
  inp.tensorValid && frameOk && copiesOk && strideOk

theorem l09_patched_accepts_benign :
    rpcFrameRegionAccept benignWitness = true := by decide

theorem l09_patched_rejects_attack :
    rpcFrameRegionAccept attackWitness = false := by decide

theorem l09_buggy_accepts_attack :
    buggyRpcFrameRegionAccept attackWitness = true := by decide

theorem l09_buggy_violates_spec :
    ¬ rpcFrameRegionSafe attackWitness.inputSize attackWitness.hdrSize attackWitness.maxFrame
        attackWitness.offset attackWitness.size attackWitness.nCopies attackWitness.stride
        attackWitness.tensorNbytes attackWitness.tensorValid
        (buggyRpcFrameRegionAccept attackWitness) := by
  intro hsafe
  have hle : attackWitness.offset + ((attackWitness.nCopies - 1) * attackWitness.stride + attackWitness.size) ≤
      attackWitness.tensorNbytes := (hsafe l09_buggy_accepts_attack).2.2.2.2.2
  exact Nat.not_le.mpr
    (by decide : attackWitness.tensorNbytes <
      attackWitness.offset + ((attackWitness.nCopies - 1) * attackWitness.stride + attackWitness.size)) hle

end LlamaCppCodeCert.BugInjection.L09
