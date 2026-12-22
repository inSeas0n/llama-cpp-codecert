/-
  LlamaCppCodeCert.BugInjection.L07 — Quantization Block-Size Divisibility Disproof
  Models reverting `gguf.cpp` L736 / `ggml-rpc.cpp` L1991 (`ne[0] % blck_size != 0`).
-/
import LlamaCppCodeCert.Spec.SecuritySpec
import LlamaCppCodeCert.Spec.TensorModel

namespace LlamaCppCodeCert.BugInjection.L07

open LlamaCppCodeCert.Spec
open LlamaCppCodeCert.Spec.Tensor

def benignWitness : QuantBlockInput :=
  { typeId := 12, ne0 := 4096, blckSize := 256, typeSize := 144, maxRowBytes := 1048576 } -- Q4_K

/-- `Q4_K` (`blck_size = 256`) row with `ne[0] = 100` (`100 % 256 = 100 != 0`), truncating blocks to 0. -/
def attackWitness : QuantBlockInput :=
  { typeId := 12, ne0 := 100, blckSize := 256, typeSize := 144, maxRowBytes := 1048576 }

/-- 1-guard-weakened model omitting `ne0 % blckSize = 0`. -/
def buggyQuantBlockAccept (inp : QuantBlockInput) : Bool :=
  decide (inp.typeId < ggmlTypeCount) &&
  decide (0 < inp.blckSize) &&
  decide (0 < inp.typeSize) &&
  decide (inp.ne0 / inp.blckSize ≤ inp.maxRowBytes / inp.typeSize)

theorem l07_patched_accepts_benign :
    quantBlockAccept benignWitness = true := by decide

theorem l07_patched_rejects_attack :
    quantBlockAccept attackWitness = false := by decide

theorem l07_buggy_accepts_attack :
    buggyQuantBlockAccept attackWitness = true := by decide

theorem l07_buggy_violates_spec :
    ¬ quantBlockSafe attackWitness.typeId attackWitness.ne0 attackWitness.blckSize
        attackWitness.typeSize attackWitness.maxRowBytes
        (buggyQuantBlockAccept attackWitness) := by
  intro hsafe
  have hmod : attackWitness.ne0 % attackWitness.blckSize = 0 :=
    (hsafe l07_buggy_accepts_attack).2.2.2.1
  exact (by decide : attackWitness.ne0 % attackWitness.blckSize ≠ 0) hmod

end LlamaCppCodeCert.BugInjection.L07
