/-
  LlamaCppCodeCert.BugInjection.L06 — GGML Byte-Stride & `ggml_nbytes` Overflow Disproof
  Models reverting `gguf.cpp` L745 (`nelements / blck_size > SIZE_MAX / type_size`).
-/
import LlamaCppCodeCert.Spec.SecuritySpec
import LlamaCppCodeCert.Spec.TensorModel

namespace LlamaCppCodeCert.BugInjection.L06

open LlamaCppCodeCert.Spec
open LlamaCppCodeCert.Spec.Tensor

def benignWitness : TensorStrideInput :=
  { ne0 := 4096, ne1 := 1024, ne2 := 2, ne3 := 1,
    blckSize := 256, typeSize := 144, sizeMax := u64Max } -- Q4_K

/-- `4 * 2^18 * 2^16 * 2^16 * 2^16 = 2^68 > UINT64_MAX`, overflowing `ggml_nbytes`. -/
def attackWitness : TensorStrideInput :=
  { ne0 := 262144, ne1 := 65536, ne2 := 65536, ne3 := 65536,
    blckSize := 1, typeSize := 4, sizeMax := u64Max }

/-- 1-guard-weakened model omitting the final `nb3 <= sizeMax / ne3` byte-size overflow guard. -/
def buggyTensorStrideBytesAccept (inp : TensorStrideInput) : Bool :=
  if decide (0 < inp.blckSize) &&
     decide (0 < inp.typeSize) &&
     decide (inp.blckSize ≤ inp.ne0) &&
     decide (inp.ne0 % inp.blckSize = 0) &&
     decide (1 ≤ inp.ne1) &&
     decide (1 ≤ inp.ne2) &&
     decide (1 ≤ inp.ne3) then
    let b0 := inp.ne0 / inp.blckSize
    let ok1 := decide (b0 ≤ inp.sizeMax / inp.typeSize)
    let nb1 := inp.typeSize * b0
    let ok2 := decide (nb1 ≤ inp.sizeMax / inp.ne1)
    let nb2 := nb1 * inp.ne1
    let ok3 := decide (nb2 ≤ inp.sizeMax / inp.ne2)
    ok1 && ok2 && ok3
  else
    false

theorem l06_patched_accepts_benign :
    tensorStrideBytesAccept benignWitness = true := by decide

theorem l06_patched_rejects_attack :
    tensorStrideBytesAccept attackWitness = false := by decide

theorem l06_buggy_accepts_attack :
    buggyTensorStrideBytesAccept attackWitness = true := by decide

theorem l06_buggy_violates_spec :
    ¬ tensorStrideBytesSafe attackWitness.ne0 attackWitness.ne1 attackWitness.ne2
        attackWitness.ne3 attackWitness.blckSize attackWitness.typeSize attackWitness.sizeMax
        (buggyTensorStrideBytesAccept attackWitness) := by
  intro hsafe
  have hle : attackWitness.typeSize * (attackWitness.ne0 / attackWitness.blckSize) *
      attackWitness.ne1 * attackWitness.ne2 * attackWitness.ne3 ≤ attackWitness.sizeMax :=
    (hsafe l06_buggy_accepts_attack).2.2.2.2.2
  exact Nat.not_le.mpr
    (by decide : attackWitness.sizeMax <
      attackWitness.typeSize * (attackWitness.ne0 / attackWitness.blckSize) *
        attackWitness.ne1 * attackWitness.ne2 * attackWitness.ne3) hle

end LlamaCppCodeCert.BugInjection.L06
