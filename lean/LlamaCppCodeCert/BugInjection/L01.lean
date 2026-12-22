/-
  LlamaCppCodeCert.BugInjection.L01 — GGUF Header `n_tensors` Allocation Overflow Disproof
  Models reverting `gguf.cpp` L508 (`n_tensors <= SIZE_MAX / sizeof(gguf_tensor_info)`).
-/
import LlamaCppCodeCert.Spec.SecuritySpec
import LlamaCppCodeCert.Spec.GgufModel

namespace LlamaCppCodeCert.BugInjection.L01

open ConstellationCore.ByteSec
open LlamaCppCodeCert.Spec
open LlamaCppCodeCert.Spec.Gguf

def benignWitness : GgufHeaderInput :=
  { magic := ggufMagicBytes, fileLen := 4096, version := 3,
    nTensors := 128, nKv := 32,
    tensorInfoSize := defaultTensorInfoSize, kvSize := defaultGgufKvSize,
    sizeMax := u64SizeMax }

/-- `48038396025285291 = (UINT64_MAX / 384) + 1`: overflows `n_tensors * sizeof(gguf_tensor_info)`. -/
def attackWitness : GgufHeaderInput :=
  { magic := ggufMagicBytes, fileLen := 4096, version := 3,
    nTensors := 48038396025285291, nKv := 4,
    tensorInfoSize := defaultTensorInfoSize, kvSize := defaultGgufKvSize,
    sizeMax := u64SizeMax }

/-- 1-guard-weakened model omitting `nTensors.toNat <= sizeMax / tensorInfoSize`. -/
def buggyGgufHeaderAccept (inp : GgufHeaderInput) : Bool :=
  sliceInBounds 0 ggufHeaderMinBytes inp.fileLen &&
  decide (inp.magic = ggufMagicBytes) &&
  decide (inp.version ≠ 0) &&
  decide (inp.version % 65536 ≠ 0) &&
  decide (ggufVersionMin ≤ inp.version ∧ inp.version ≤ ggufVersionMax) &&
  decide (0 < inp.tensorInfoSize) &&
  decide (0 < inp.kvSize) &&
  decide (0 ≤ inp.nTensors) &&
  decide (0 ≤ inp.nKv) &&
  decide (inp.nKv.toNat ≤ inp.sizeMax / inp.kvSize)

theorem l01_patched_accepts_benign :
    ggufHeaderAccept benignWitness = true := by decide

theorem l01_patched_rejects_attack :
    ggufHeaderAccept attackWitness = false := by decide

theorem l01_buggy_accepts_attack :
    buggyGgufHeaderAccept attackWitness = true := by decide

theorem l01_buggy_violates_spec :
    ¬ ggufHeaderSafe attackWitness.fileLen attackWitness.version attackWitness.nTensors
        attackWitness.nKv attackWitness.tensorInfoSize attackWitness.kvSize attackWitness.sizeMax
        (buggyGgufHeaderAccept attackWitness) := by
  intro hsafe
  have hmul : attackWitness.nTensors.toNat * attackWitness.tensorInfoSize ≤ attackWitness.sizeMax :=
    (hsafe l01_buggy_accepts_attack).2.2.2.1
  exact Nat.not_le.mpr (by decide : attackWitness.sizeMax < attackWitness.nTensors.toNat * attackWitness.tensorInfoSize) hmul

end LlamaCppCodeCert.BugInjection.L01
