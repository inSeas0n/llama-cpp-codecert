/-
  LlamaCppCodeCert.BugInjection.L04 — GGUF `GGML_PAD` Wraparound Near `SIZE_MAX` Disproof
  Models reverting `gguf.cpp` L801 (`nbytes > SIZE_MAX - (ctx->alignment - 1)`).
-/
import LlamaCppCodeCert.Spec.SecuritySpec
import LlamaCppCodeCert.Spec.GgufModel

namespace LlamaCppCodeCert.BugInjection.L04

open LlamaCppCodeCert.Spec
open LlamaCppCodeCert.Spec.Gguf

def benignWitness : GgufAlignPadInput :=
  { nbytes := 4096, accSize := 8192, alignment := 32, sizeMax := u64SizeMax }

/-- `nbytes = UINT64_MAX - 15` wraps `nbytes + (32 - 1)` past `UINT64_MAX` (`gguf.cpp` L799-801). -/
def attackWitness : GgufAlignPadInput :=
  { nbytes := u64SizeMax - 15, accSize := 0, alignment := 32, sizeMax := u64SizeMax }

/-- 1-guard-weakened model omitting `nbytes <= sizeMax - (alignment - 1)` (simulating wrapped `GGML_PAD` = 0). -/
def buggyGgufAlignPadAccept (inp : GgufAlignPadInput) : Bool :=
  if isPow2Nat inp.alignment then
    let wrapped := (((inp.nbytes + inp.alignment - 1) % (inp.sizeMax + 1)) / inp.alignment) * inp.alignment
    decide (inp.accSize ≤ inp.sizeMax) && decide (wrapped ≤ inp.sizeMax - inp.accSize)
  else
    false

theorem l04_patched_accepts_benign :
    ggufAlignPadAccept benignWitness = true := by decide

theorem l04_patched_rejects_attack :
    ggufAlignPadAccept attackWitness = false := by decide

theorem l04_buggy_accepts_attack :
    buggyGgufAlignPadAccept attackWitness = true := by decide

theorem l04_buggy_violates_spec :
    ¬ ggufAlignPadSafe attackWitness.nbytes attackWitness.accSize
        attackWitness.alignment attackWitness.sizeMax
        (buggyGgufAlignPadAccept attackWitness) := by
  intro hsafe
  have hle : attackWitness.nbytes + (attackWitness.alignment - 1) ≤ attackWitness.sizeMax :=
    (hsafe l04_buggy_accepts_attack).2.2.1
  exact Nat.not_le.mpr
    (by decide : attackWitness.sizeMax < attackWitness.nbytes + (attackWitness.alignment - 1)) hle

end LlamaCppCodeCert.BugInjection.L04
