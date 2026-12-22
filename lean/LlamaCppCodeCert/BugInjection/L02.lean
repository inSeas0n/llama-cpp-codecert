/-
  LlamaCppCodeCert.BugInjection.L02 — GGUF String OOB Length Past Remaining Bytes Disproof
  Models reverting `gguf.cpp` L334 (`size <= nbytes_remain`).
-/
import LlamaCppCodeCert.Spec.SecuritySpec
import LlamaCppCodeCert.Spec.GgufModel

namespace LlamaCppCodeCert.BugInjection.L02

open ConstellationCore.ByteSec
open LlamaCppCodeCert.Spec
open LlamaCppCodeCert.Spec.Gguf

def benignWitness : GgufStrInput :=
  { curOff := 24, strLen := 5, fileLen := 128,
    isKey := true, isTensorName := false,
    bytes := [108, 108, 97, 109, 97] } -- "llama"

/-- Declares `strLen = 4096` at offset `24` inside a `128`-byte file (OOB read past EOF). -/
def attackWitness : GgufStrInput :=
  { curOff := 24, strLen := 4096, fileLen := 128,
    isKey := false, isTensorName := false,
    bytes := [] }

/-- 1-guard-weakened model omitting `sliceInBounds (curOff + 8) strLen fileLen`. -/
def buggyGgufStrAccept (inp : GgufStrInput) : Bool :=
  let prefixOk := sliceInBounds inp.curOff 8 inp.fileLen
  let maxOk := frameBoundOk inp.strLen inp.strLen ggufMaxStringLength
  let keyOk :=
    if inp.isKey then
      decide (0 < inp.strLen) && decide (inp.bytes.length = inp.strLen) && noNullBytes inp.bytes
    else
      true
  let nameOk :=
    if inp.isTensorName then
      decide (inp.strLen < ggmlMaxName) && decide (inp.bytes.length = inp.strLen) && noNullBytes inp.bytes
    else
      true
  prefixOk && maxOk && keyOk && nameOk

theorem l02_patched_accepts_benign :
    ggufStrAccept benignWitness = true := by decide

theorem l02_patched_rejects_attack :
    ggufStrAccept attackWitness = false := by decide

theorem l02_buggy_accepts_attack :
    buggyGgufStrAccept attackWitness = true := by decide

theorem l02_buggy_violates_spec :
    ¬ ggufStrSafe attackWitness.curOff attackWitness.strLen attackWitness.fileLen
        attackWitness.isKey attackWitness.bytes (buggyGgufStrAccept attackWitness) := by
  intro hsafe
  have hle : attackWitness.curOff + 8 + attackWitness.strLen ≤ attackWitness.fileLen :=
    (hsafe l02_buggy_accepts_attack).1
  exact Nat.not_le.mpr (by decide : attackWitness.fileLen < attackWitness.curOff + 8 + attackWitness.strLen) hle

end LlamaCppCodeCert.BugInjection.L02
