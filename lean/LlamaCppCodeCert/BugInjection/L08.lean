/-
  LlamaCppCodeCert.BugInjection.L08 — GGUF Tensor Data-Section OOB Offset Disproof
  Models reverting `llama-model-loader.h` L45 / `gguf.cpp` data-section containment check.
-/
import LlamaCppCodeCert.Spec.SecuritySpec
import LlamaCppCodeCert.Spec.GgufModel

namespace LlamaCppCodeCert.BugInjection.L08

open ConstellationCore.ByteSec
open LlamaCppCodeCert.Spec
open LlamaCppCodeCert.Spec.Gguf

def benignWitness : TensorSpanInput :=
  { dataOff := 512, dataSize := 1024, fileSize := 1536,
    tensorOff := 256, tensorBytes := 512, expectedOff := 256, alignment := 32 }

/-- Tensor at `tensorOff = 768` with `tensorBytes = 512` overflows `dataSize = 1024` and `fileSize = 1536`. -/
def attackWitness : TensorSpanInput :=
  { dataOff := 512, dataSize := 1024, fileSize := 1536,
    tensorOff := 768, tensorBytes := 512, expectedOff := 768, alignment := 32 }

/-- 1-guard-weakened model omitting `sliceInBounds tensorOff tensorBytes dataSize`. -/
def buggyTensorSpanAccept (inp : TensorSpanInput) : Bool :=
  decide (inp.tensorOff = inp.expectedOff) &&
  isPow2Nat inp.alignment &&
  sliceInBounds inp.dataOff inp.dataSize inp.fileSize

theorem l08_patched_accepts_benign :
    tensorSpanAccept benignWitness = true := by decide

theorem l08_patched_rejects_attack :
    tensorSpanAccept attackWitness = false := by decide

theorem l08_buggy_accepts_attack :
    buggyTensorSpanAccept attackWitness = true := by decide

theorem l08_buggy_violates_spec :
    ¬ tensorSpanSafe attackWitness.dataOff attackWitness.dataSize attackWitness.fileSize
        attackWitness.tensorOff attackWitness.tensorBytes attackWitness.expectedOff
        (buggyTensorSpanAccept attackWitness) := by
  intro hsafe
  have hle : attackWitness.tensorOff + attackWitness.tensorBytes ≤ attackWitness.dataSize :=
    (hsafe l08_buggy_accepts_attack).2.2
  exact Nat.not_le.mpr
    (by decide : attackWitness.dataSize < attackWitness.tensorOff + attackWitness.tensorBytes) hle

end LlamaCppCodeCert.BugInjection.L08
