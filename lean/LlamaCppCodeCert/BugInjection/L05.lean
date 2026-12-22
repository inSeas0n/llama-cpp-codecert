/-
  LlamaCppCodeCert.BugInjection.L05 — GGML 4D Tensor Dimension Product `int64_t` Overflow Disproof
  Models reverting `gguf.cpp` L697 / `ggml.c` L1855 (`INT64_MAX / ne[i] < current_nelements`).
-/
import LlamaCppCodeCert.Spec.SecuritySpec
import LlamaCppCodeCert.Spec.TensorModel

namespace LlamaCppCodeCert.BugInjection.L05

open LlamaCppCodeCert.Spec
open LlamaCppCodeCert.Spec.Tensor

def benignWitness : TensorShapeInput :=
  { nDims := 2, ne0 := 4096, ne1 := 4096, ne2 := 1, ne3 := 1 }

/-- `2^31 * 2^31 * 4 * 1 = 2^64 > INT64_MAX`, overflowing signed 64-bit element count. -/
def attackWitness : TensorShapeInput :=
  { nDims := 3, ne0 := 2147483648, ne1 := 2147483648, ne2 := 4, ne3 := 1 }

/-- 1-guard-weakened model omitting `mulStepFitsInt64` multiplication overflow guards. -/
def buggyTensorShapeAccept (inp : TensorShapeInput) : Bool :=
  decide (1 ≤ inp.nDims ∧ inp.nDims ≤ ggmlMaxDims) &&
  decide (0 ≤ inp.ne0 ∧ inp.ne0 ≤ int64Max) &&
  decide (0 ≤ inp.ne1 ∧ inp.ne1 ≤ int64Max) &&
  decide (0 ≤ inp.ne2 ∧ inp.ne2 ≤ int64Max) &&
  decide (0 ≤ inp.ne3 ∧ inp.ne3 ≤ int64Max)

theorem l05_patched_accepts_benign :
    tensorShapeAccept benignWitness = true := by decide

theorem l05_patched_rejects_attack :
    tensorShapeAccept attackWitness = false := by decide

theorem l05_buggy_accepts_attack :
    buggyTensorShapeAccept attackWitness = true := by decide

theorem l05_buggy_violates_spec :
    ¬ tensorShapeSafe attackWitness.nDims attackWitness.ne0 attackWitness.ne1
        attackWitness.ne2 attackWitness.ne3 (buggyTensorShapeAccept attackWitness) := by
  intro hsafe
  have hle : attackWitness.ne0 * attackWitness.ne1 * attackWitness.ne2 * attackWitness.ne3 ≤
      9223372036854775807 := (hsafe l05_buggy_accepts_attack).2.2.2.2.2.2
  exact Int.not_le.mpr
    (by decide : (9223372036854775807 : Int) <
      attackWitness.ne0 * attackWitness.ne1 * attackWitness.ne2 * attackWitness.ne3) hle

end LlamaCppCodeCert.BugInjection.L05
