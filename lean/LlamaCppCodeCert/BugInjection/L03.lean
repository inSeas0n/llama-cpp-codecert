/-
  LlamaCppCodeCert.BugInjection.L03 — GGUF Array Element-Size Remaining-Bytes OOB Disproof
  Models reverting `gguf.cpp` L295 (`nbytes_remain < n * sizeof(T)`).
-/
import LlamaCppCodeCert.Spec.SecuritySpec
import LlamaCppCodeCert.Spec.GgufModel

namespace LlamaCppCodeCert.BugInjection.L03

open ConstellationCore.ByteSec
open LlamaCppCodeCert.Spec
open LlamaCppCodeCert.Spec.Gguf

def benignWitness : GgufArrayInput :=
  { elemType := 4, n := 64, nbytesRemain := 4096, sizeMax := u64SizeMax } -- 64 * u32 = 256 B <= 4096 B

/-- Declares `1000` `uint64_t` elements (`8000 B`) with only `1024 B` remaining in buffer. -/
def attackWitness : GgufArrayInput :=
  { elemType := 10, n := 1000, nbytesRemain := 1024, sizeMax := u64SizeMax }

/-- 1-guard-weakened model omitting `sliceInBounds 0 (n * eSz) nbytesRemain`. -/
def buggyGgufArrayAccept (inp : GgufArrayInput) : Bool :=
  let eSz := ggufWireElemSize inp.elemType
  decide (inp.elemType < ggufTypeCount) &&
  decide (inp.elemType ≠ ggufTypeArray) &&
  decide (0 < eSz) &&
  frameBoundOk inp.n inp.n ggufMaxArrayElements &&
  decide (inp.n ≤ inp.sizeMax / eSz)

theorem l03_patched_accepts_benign :
    ggufArrayAccept benignWitness = true := by decide

theorem l03_patched_rejects_attack :
    ggufArrayAccept attackWitness = false := by decide

theorem l03_buggy_accepts_attack :
    buggyGgufArrayAccept attackWitness = true := by decide

theorem l03_buggy_violates_spec :
    ¬ ggufArraySafe attackWitness.elemType attackWitness.n
        (ggufWireElemSize attackWitness.elemType) attackWitness.nbytesRemain
        attackWitness.sizeMax (buggyGgufArrayAccept attackWitness) := by
  intro hsafe
  have hle : attackWitness.n * ggufWireElemSize attackWitness.elemType ≤ attackWitness.nbytesRemain :=
    (hsafe l03_buggy_accepts_attack).2.2.2.2.2
  exact Nat.not_le.mpr
    (by decide : attackWitness.nbytesRemain < attackWitness.n * ggufWireElemSize attackWitness.elemType) hle

end LlamaCppCodeCert.BugInjection.L03
