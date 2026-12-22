/-
  LlamaCppCodeCert.BugInjection.L11 — Vocab Loader `n_scores < n_tokens` Heap Over-Read Disproof
  Models reverting `llama-vocab.cpp` L3176 (`if (n_scores < n_tokens) throw`).
-/
import LlamaCppCodeCert.Spec.SecuritySpec
import LlamaCppCodeCert.Spec.RpcLoaderModel

namespace LlamaCppCodeCert.BugInjection.L11

open ConstellationCore.ByteSec
open LlamaCppCodeCert.Spec
open LlamaCppCodeCert.Spec.RpcLoader

def benignWitness : VocabBoundsInput :=
  { nTokens := 32000, nScores := 32000, nToktypes := 32000,
    hasScores := true, hasToktypes := true,
    token := 100, pieceLen := 8, lstrip := 0, bufLen := 64 }

/-- `nScores = 16 < nTokens = 32000`: heap buffer over-read `scores[i]` at `llama-vocab.cpp` L3216. -/
def attackWitness : VocabBoundsInput :=
  { nTokens := 32000, nScores := 16, nToktypes := 32000,
    hasScores := true, hasToktypes := true,
    token := 100, pieceLen := 8, lstrip := 0, bufLen := 64 }

/-- 1-guard-weakened model omitting `nTokens <= nScores` when `hasScores = true`. -/
def buggyVocabBoundsAccept (inp : VocabBoundsInput) : Bool :=
  let typesOk := if inp.hasToktypes then decide (inp.nTokens ≤ inp.nToktypes) else true
  let tokenOk := decide (0 ≤ inp.token) && decide (inp.token.toNat < inp.nTokens)
  let pieceOk := decide (inp.pieceLen < int32MaxNat)
  let skip := Nat.min inp.lstrip inp.pieceLen
  let copyLen := inp.pieceLen - skip
  let bufOk := decide (0 ≤ inp.bufLen) && sliceInBounds 0 copyLen inp.bufLen.toNat
  typesOk && tokenOk && pieceOk && bufOk

theorem l11_patched_accepts_benign :
    vocabBoundsAccept benignWitness = true := by decide

theorem l11_patched_rejects_attack :
    vocabBoundsAccept attackWitness = false := by decide

theorem l11_buggy_accepts_attack :
    buggyVocabBoundsAccept attackWitness = true := by decide

theorem l11_buggy_violates_spec :
    ¬ vocabBoundsSafe attackWitness.nTokens attackWitness.nScores attackWitness.nToktypes
        attackWitness.pieceLen attackWitness.lstrip attackWitness.token attackWitness.bufLen
        attackWitness.hasScores attackWitness.hasToktypes
        (buggyVocabBoundsAccept attackWitness) := by
  intro hsafe
  have hle : attackWitness.nTokens ≤ attackWitness.nScores :=
    (hsafe l11_buggy_accepts_attack).1 rfl
  exact Nat.not_le.mpr (by decide : attackWitness.nScores < attackWitness.nTokens) hle

end LlamaCppCodeCert.BugInjection.L11
