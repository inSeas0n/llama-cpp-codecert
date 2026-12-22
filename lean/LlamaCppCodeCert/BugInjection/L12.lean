/-
  LlamaCppCodeCert.BugInjection.L12 — Model Loader Unaligned Mmap Data Offset Disproof
  Models reverting `llama-model-loader.cpp` L783 (`use_mmap && data_offset % tensor_align != 0`).
-/
import LlamaCppCodeCert.Spec.SecuritySpec
import LlamaCppCodeCert.Spec.RpcLoaderModel

namespace LlamaCppCodeCert.BugInjection.L12

open ConstellationCore.ByteSec
open LlamaCppCodeCert.Spec
open LlamaCppCodeCert.Spec.RpcLoader

def benignWitness : MmapSpanAlignInput :=
  { dataOff := 512, tensorOff := 0, tensorBytes := 256,
    rangeOff := 0, rangeSize := 128, mmapSize := 4096, fileSize := 4096,
    tensorAlign := 32, useMmap := true }

/-- `dataOff = 520` is misaligned mod `32` (`520 % 32 = 8 != 0`), violating mmap tensor alignment. -/
def attackWitness : MmapSpanAlignInput :=
  { dataOff := 520, tensorOff := 0, tensorBytes := 256,
    rangeOff := 0, rangeSize := 128, mmapSize := 4096, fileSize := 4096,
    tensorAlign := 32, useMmap := true }

/-- 1-guard-weakened model omitting `dataOff % tensorAlign = 0` under `useMmap = true`. -/
def buggyMmapSpanAlignAccept (inp : MmapSpanAlignInput) : Bool :=
  let mapBoundsOk := decide (inp.mmapSize ≤ inp.fileSize)
  let weightOff := inp.dataOff + inp.tensorOff
  let weightOk := sliceInBounds weightOff inp.tensorBytes inp.mmapSize
  let subRangeOk := sliceInBounds inp.rangeOff inp.rangeSize inp.tensorBytes
  mapBoundsOk && weightOk && subRangeOk

theorem l12_patched_accepts_benign :
    mmapSpanAlignAccept benignWitness = true := by decide

theorem l12_patched_rejects_attack :
    mmapSpanAlignAccept attackWitness = false := by decide

theorem l12_buggy_accepts_attack :
    buggyMmapSpanAlignAccept attackWitness = true := by decide

theorem l12_buggy_violates_spec :
    ¬ mmapSpanAlignSafe attackWitness.dataOff attackWitness.tensorOff attackWitness.tensorBytes
        attackWitness.rangeOff attackWitness.rangeSize attackWitness.mmapSize attackWitness.fileSize
        attackWitness.tensorAlign attackWitness.useMmap
        (buggyMmapSpanAlignAccept attackWitness) := by
  intro hsafe
  have hmod : attackWitness.dataOff % attackWitness.tensorAlign = 0 :=
    ((hsafe l12_buggy_accepts_attack).1 rfl).2
  exact (by decide : attackWitness.dataOff % attackWitness.tensorAlign ≠ 0) hmod

end LlamaCppCodeCert.BugInjection.L12
