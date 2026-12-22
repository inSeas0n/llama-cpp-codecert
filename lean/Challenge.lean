import LlamaCppCodeCert

/-
  Challenge.lean — Palomar 5-Kernel Challenge & Axiom-Pin Specification
  Target: ggml-org/llama.cpp (commit 5ceda6dfc410503d493fb303e9ddb72e0b4ef6f5, MIT)
  Restates 32 headline theorems across L01–L12 + Pillar 6 (ByteSec) + Pillar 7 (AbstractEqSat)
  + all 12 BugInjection disproofs as anonymous `example` statements (zero Challenge-local wrapper
  theorems), paired with 39 `#guard_msgs` `#print axioms` pins strictly within <= {propext}.
-/

open ConstellationCore.ByteSec
open LlamaCppCodeCert
open LlamaCppCodeCert.Spec
open LlamaCppCodeCert.Spec.Gguf
open LlamaCppCodeCert.Spec.Tensor
open LlamaCppCodeCert.Spec.RpcLoader
open LlamaCppCodeCert.Proofs

/-! ### Anonymous Headline Restatements (Palomar Convention, 32 Examples) -/

example (inp : GgufHeaderInput) :
    ggufHeaderSafe inp.fileLen inp.version inp.nTensors inp.nKv
      inp.tensorInfoSize inp.kvSize inp.sizeMax (ggufHeaderAccept inp) :=
  l01_ggufHeader_sound inp

example (inp : GgufStrInput) :
    ggufStrSafe inp.curOff inp.strLen inp.fileLen inp.isKey inp.bytes (ggufStrAccept inp) :=
  l02_ggufStr_sound inp

example (inp : GgufStrInput) (hkey : inp.isKey = true) (hnul : (0 : Nat) ∈ inp.bytes) :
    ggufStrAccept inp = false :=
  l02_ggufStr_key_rejects_nul_byte inp hkey hnul

example (inp : GgufArrayInput) :
    ggufArraySafe inp.elemType inp.n (ggufWireElemSize inp.elemType)
      inp.nbytesRemain inp.sizeMax (ggufArrayAccept inp) :=
  l03_ggufArray_sound inp

example (inp : GgufArrayInput) (k : Nat) (hacc : ggufArrayAccept inp = true) (hk : k ≤ inp.n) :
    sliceInBounds 0 (k * ggufWireElemSize inp.elemType) inp.nbytesRemain = true ∧
    sliceInBounds (k * ggufWireElemSize inp.elemType)
      ((inp.n - k) * ggufWireElemSize inp.elemType) inp.nbytesRemain = true :=
  l03_ggufArray_prefix_slice_safe inp k hacc hk

example (inp : GgufAlignPadInput) :
    ggufAlignPadSafe inp.nbytes inp.accSize inp.alignment inp.sizeMax (ggufAlignPadAccept inp) :=
  l04_ggufAlignPad_sound inp

example (inp : GgufAlignPadInput) (hacc : ggufAlignPadAccept inp = true) :
    (0 : Int) < (inp.alignment : Int) ∧
    (0 : Int) ≤ (inp.accSize : Int) + (ggmlPad inp.nbytes inp.alignment : Int) :=
  l04_alignPad_abstract_sign_chain inp hacc

example (inp : TensorShapeInput) :
    tensorShapeSafe inp.nDims inp.ne0 inp.ne1 inp.ne2 inp.ne3 (tensorShapeAccept inp) :=
  l05_tensorShape_sound inp

example (inp : TensorShapeInput) (hacc : tensorShapeAccept inp = true) :
    (0 : Int) ≤ inp.ne0 * inp.ne1 * inp.ne2 * inp.ne3 :=
  l05_tensorShape_abstract_nonneg_product inp hacc

example (inp : TensorStrideInput) :
    tensorStrideBytesSafe inp.ne0 inp.ne1 inp.ne2 inp.ne3 inp.blckSize inp.typeSize inp.sizeMax
      (tensorStrideBytesAccept inp) :=
  l06_tensorStrideBytes_sound inp

example (inp : TensorStrideInput) (hacc : tensorStrideBytesAccept inp = true) :
    let (_, nb1, _, nb3, _) := computeContiguousStrides inp
    (0 : Int) < (nb3 : Int) ∧ (inp.typeSize : Int) ≤ (nb1 : Int) :=
  l06_tensorStride_abstract_pos_chain inp hacc

example (inp : QuantBlockInput) :
    quantBlockSafe inp.typeId inp.ne0 inp.blckSize inp.typeSize inp.maxRowBytes
      (quantBlockAccept inp) :=
  l07_quantBlock_sound inp

example (inp : QuantBlockInput) (hacc : quantBlockAccept inp = true) :
    (inp.ne0 / inp.blckSize) * inp.blckSize = inp.ne0 :=
  l07_quantBlock_exact_block_reconstruct inp hacc

example (inp : TensorSpanInput) :
    tensorSpanSafe inp.dataOff inp.dataSize inp.fileSize inp.tensorOff inp.tensorBytes inp.expectedOff
      (tensorSpanAccept inp) :=
  l08_tensorSpan_sound inp

example (inp : RpcFrameRegionInput) :
    rpcFrameRegionSafe inp.inputSize inp.hdrSize inp.maxFrame inp.offset inp.size
      inp.nCopies inp.stride inp.tensorNbytes inp.tensorValid (rpcFrameRegionAccept inp) :=
  l09_rpcFrameRegion_sound inp

example (inp : RpcGraphNodeInput) :
    rpcGraphDagSafe inp.id inp.opId inp.curIdx inp.nTensors inp.srcIdx
      (rpcOpHasClientPtrs inp.opId) inp.hasBuf inp.hasData inp.hasSrc
      (rpcGraphDagAccept inp) :=
  l10_rpcGraphDag_sound inp

example (inp : VocabBoundsInput) :
    vocabBoundsSafe inp.nTokens inp.nScores inp.nToktypes inp.pieceLen inp.lstrip
      inp.token inp.bufLen inp.hasScores inp.hasToktypes (vocabBoundsAccept inp) :=
  l11_vocabBounds_sound inp

example (inp : MmapSpanAlignInput) :
    mmapSpanAlignSafe inp.dataOff inp.tensorOff inp.tensorBytes inp.rangeOff inp.rangeSize
      inp.mmapSize inp.fileSize inp.tensorAlign inp.useMmap (mmapSpanAlignAccept inp) :=
  l12_mmapSpanAlign_sound inp

example (inp : MmapSpanAlignInput) (hacc : mmapSpanAlignAccept inp = true) :
    sliceInBounds (inp.dataOff + inp.tensorOff + inp.rangeOff) inp.rangeSize inp.fileSize = true ∧
    ((inp.dataOff + inp.tensorOff : Nat) : Int) ≤
      ((inp.dataOff + inp.tensorOff : Nat) : Int) + ((inp.rangeOff : Int) + (inp.rangeSize : Int)) :=
  l12_mmapSpan_subrange_transitive_safe inp hacc

example :
    ¬ ggufHeaderSafe BugInjection.L01.attackWitness.fileLen BugInjection.L01.attackWitness.version
        BugInjection.L01.attackWitness.nTensors BugInjection.L01.attackWitness.nKv
        BugInjection.L01.attackWitness.tensorInfoSize BugInjection.L01.attackWitness.kvSize
        BugInjection.L01.attackWitness.sizeMax
        (BugInjection.L01.buggyGgufHeaderAccept BugInjection.L01.attackWitness) :=
  BugInjection.L01.l01_buggy_violates_spec

example :
    ¬ ggufStrSafe BugInjection.L02.attackWitness.curOff BugInjection.L02.attackWitness.strLen
        BugInjection.L02.attackWitness.fileLen BugInjection.L02.attackWitness.isKey
        BugInjection.L02.attackWitness.bytes
        (BugInjection.L02.buggyGgufStrAccept BugInjection.L02.attackWitness) :=
  BugInjection.L02.l02_buggy_violates_spec

example :
    ¬ ggufArraySafe BugInjection.L03.attackWitness.elemType BugInjection.L03.attackWitness.n
        (ggufWireElemSize BugInjection.L03.attackWitness.elemType)
        BugInjection.L03.attackWitness.nbytesRemain BugInjection.L03.attackWitness.sizeMax
        (BugInjection.L03.buggyGgufArrayAccept BugInjection.L03.attackWitness) :=
  BugInjection.L03.l03_buggy_violates_spec

example :
    ¬ ggufAlignPadSafe BugInjection.L04.attackWitness.nbytes BugInjection.L04.attackWitness.accSize
        BugInjection.L04.attackWitness.alignment BugInjection.L04.attackWitness.sizeMax
        (BugInjection.L04.buggyGgufAlignPadAccept BugInjection.L04.attackWitness) :=
  BugInjection.L04.l04_buggy_violates_spec

example :
    ¬ tensorShapeSafe BugInjection.L05.attackWitness.nDims BugInjection.L05.attackWitness.ne0
        BugInjection.L05.attackWitness.ne1 BugInjection.L05.attackWitness.ne2
        BugInjection.L05.attackWitness.ne3
        (BugInjection.L05.buggyTensorShapeAccept BugInjection.L05.attackWitness) :=
  BugInjection.L05.l05_buggy_violates_spec

example :
    ¬ tensorStrideBytesSafe BugInjection.L06.attackWitness.ne0 BugInjection.L06.attackWitness.ne1
        BugInjection.L06.attackWitness.ne2 BugInjection.L06.attackWitness.ne3
        BugInjection.L06.attackWitness.blckSize BugInjection.L06.attackWitness.typeSize
        BugInjection.L06.attackWitness.sizeMax
        (BugInjection.L06.buggyTensorStrideBytesAccept BugInjection.L06.attackWitness) :=
  BugInjection.L06.l06_buggy_violates_spec

example :
    ¬ quantBlockSafe BugInjection.L07.attackWitness.typeId BugInjection.L07.attackWitness.ne0
        BugInjection.L07.attackWitness.blckSize BugInjection.L07.attackWitness.typeSize
        BugInjection.L07.attackWitness.maxRowBytes
        (BugInjection.L07.buggyQuantBlockAccept BugInjection.L07.attackWitness) :=
  BugInjection.L07.l07_buggy_violates_spec

example :
    ¬ tensorSpanSafe BugInjection.L08.attackWitness.dataOff BugInjection.L08.attackWitness.dataSize
        BugInjection.L08.attackWitness.fileSize BugInjection.L08.attackWitness.tensorOff
        BugInjection.L08.attackWitness.tensorBytes BugInjection.L08.attackWitness.expectedOff
        (BugInjection.L08.buggyTensorSpanAccept BugInjection.L08.attackWitness) :=
  BugInjection.L08.l08_buggy_violates_spec

example :
    ¬ rpcFrameRegionSafe BugInjection.L09.attackWitness.inputSize BugInjection.L09.attackWitness.hdrSize
        BugInjection.L09.attackWitness.maxFrame BugInjection.L09.attackWitness.offset
        BugInjection.L09.attackWitness.size BugInjection.L09.attackWitness.nCopies
        BugInjection.L09.attackWitness.stride BugInjection.L09.attackWitness.tensorNbytes
        BugInjection.L09.attackWitness.tensorValid
        (BugInjection.L09.buggyRpcFrameRegionAccept BugInjection.L09.attackWitness) :=
  BugInjection.L09.l09_buggy_violates_spec

example :
    ¬ rpcGraphDagSafe BugInjection.L10.attackWitness.id BugInjection.L10.attackWitness.opId
        BugInjection.L10.attackWitness.curIdx BugInjection.L10.attackWitness.nTensors
        BugInjection.L10.attackWitness.srcIdx (rpcOpHasClientPtrs BugInjection.L10.attackWitness.opId)
        BugInjection.L10.attackWitness.hasBuf BugInjection.L10.attackWitness.hasData
        BugInjection.L10.attackWitness.hasSrc
        (BugInjection.L10.buggyRpcGraphDagAccept BugInjection.L10.attackWitness) :=
  BugInjection.L10.l10_buggy_violates_spec

example :
    ¬ vocabBoundsSafe BugInjection.L11.attackWitness.nTokens BugInjection.L11.attackWitness.nScores
        BugInjection.L11.attackWitness.nToktypes BugInjection.L11.attackWitness.pieceLen
        BugInjection.L11.attackWitness.lstrip BugInjection.L11.attackWitness.token
        BugInjection.L11.attackWitness.bufLen BugInjection.L11.attackWitness.hasScores
        BugInjection.L11.attackWitness.hasToktypes
        (BugInjection.L11.buggyVocabBoundsAccept BugInjection.L11.attackWitness) :=
  BugInjection.L11.l11_buggy_violates_spec

example :
    ¬ mmapSpanAlignSafe BugInjection.L12.attackWitness.dataOff BugInjection.L12.attackWitness.tensorOff
        BugInjection.L12.attackWitness.tensorBytes BugInjection.L12.attackWitness.rangeOff
        BugInjection.L12.attackWitness.rangeSize BugInjection.L12.attackWitness.mmapSize
        BugInjection.L12.attackWitness.fileSize BugInjection.L12.attackWitness.tensorAlign
        BugInjection.L12.attackWitness.useMmap
        (BugInjection.L12.buggyMmapSpanAlignAccept BugInjection.L12.attackWitness) :=
  BugInjection.L12.l12_buggy_violates_spec

example
    (i1 : GgufHeaderInput) (i2 : GgufStrInput) (i3 : GgufArrayInput) (i4 : GgufAlignPadInput)
    (i5 : TensorShapeInput) (i6 : TensorStrideInput) (i7 : QuantBlockInput) (i8 : TensorSpanInput)
    (i9 : RpcFrameRegionInput) (i10 : RpcGraphNodeInput) (i11 : VocabBoundsInput) (i12 : MmapSpanAlignInput) :
    ggufHeaderSafe i1.fileLen i1.version i1.nTensors i1.nKv i1.tensorInfoSize i1.kvSize i1.sizeMax (ggufHeaderAccept i1) ∧
    ggufStrSafe i2.curOff i2.strLen i2.fileLen i2.isKey i2.bytes (ggufStrAccept i2) ∧
    ggufArraySafe i3.elemType i3.n (ggufWireElemSize i3.elemType) i3.nbytesRemain i3.sizeMax (ggufArrayAccept i3) ∧
    ggufAlignPadSafe i4.nbytes i4.accSize i4.alignment i4.sizeMax (ggufAlignPadAccept i4) ∧
    tensorShapeSafe i5.nDims i5.ne0 i5.ne1 i5.ne2 i5.ne3 (tensorShapeAccept i5) ∧
    tensorStrideBytesSafe i6.ne0 i6.ne1 i6.ne2 i6.ne3 i6.blckSize i6.typeSize i6.sizeMax (tensorStrideBytesAccept i6) ∧
    quantBlockSafe i7.typeId i7.ne0 i7.blckSize i7.typeSize i7.maxRowBytes (quantBlockAccept i7) ∧
    tensorSpanSafe i8.dataOff i8.dataSize i8.fileSize i8.tensorOff i8.tensorBytes i8.expectedOff (tensorSpanAccept i8) ∧
    rpcFrameRegionSafe i9.inputSize i9.hdrSize i9.maxFrame i9.offset i9.size i9.nCopies i9.stride i9.tensorNbytes i9.tensorValid (rpcFrameRegionAccept i9) ∧
    rpcGraphDagSafe i10.id i10.opId i10.curIdx i10.nTensors i10.srcIdx (rpcOpHasClientPtrs i10.opId) i10.hasBuf i10.hasData i10.hasSrc (rpcGraphDagAccept i10) ∧
    vocabBoundsSafe i11.nTokens i11.nScores i11.nToktypes i11.pieceLen i11.lstrip i11.token i11.bufLen i11.hasScores i11.hasToktypes (vocabBoundsAccept i11) ∧
    mmapSpanAlignSafe i12.dataOff i12.tensorOff i12.tensorBytes i12.rangeOff i12.rangeSize i12.mmapSize i12.fileSize i12.tensorAlign i12.useMmap (mmapSpanAlignAccept i12) :=
  master_l01_through_l12_all_safe i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12

/-! ### Exact Palomar `#print axioms` Pins (39 Headline Theorems, strictly <= {propext}) -/

/-- info: 'LlamaCppCodeCert.Proofs.l01_ggufHeader_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l01_ggufHeader_sound

/-- info: 'LlamaCppCodeCert.Proofs.l02_ggufStr_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l02_ggufStr_sound

/-- info: 'LlamaCppCodeCert.Proofs.l02_ggufStr_key_rejects_nul_byte' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l02_ggufStr_key_rejects_nul_byte

/-- info: 'LlamaCppCodeCert.Proofs.l03_ggufArray_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l03_ggufArray_sound

/-- info: 'LlamaCppCodeCert.Proofs.l03_ggufArray_prefix_slice_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l03_ggufArray_prefix_slice_safe

/-- info: 'LlamaCppCodeCert.Proofs.l04_ggufAlignPad_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l04_ggufAlignPad_sound

/-- info: 'LlamaCppCodeCert.Proofs.l04_alignPad_abstract_sign_chain' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l04_alignPad_abstract_sign_chain

/-- info: 'LlamaCppCodeCert.Proofs.l05_tensorShape_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l05_tensorShape_sound

/-- info: 'LlamaCppCodeCert.Proofs.l05_tensorShape_abstract_nonneg_product' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l05_tensorShape_abstract_nonneg_product

/-- info: 'LlamaCppCodeCert.Proofs.l05_tensorShape_positive_dims_strict_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l05_tensorShape_positive_dims_strict_pos

/-- info: 'LlamaCppCodeCert.Proofs.l06_tensorStrideBytes_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l06_tensorStrideBytes_sound

/-- info: 'LlamaCppCodeCert.Proofs.l06_tensorStride_abstract_pos_chain' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l06_tensorStride_abstract_pos_chain

/-- info: 'LlamaCppCodeCert.Proofs.l06_tensorStride_strict_growth' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l06_tensorStride_strict_growth

/-- info: 'LlamaCppCodeCert.Proofs.l06_rpcTensorNbytes_non_overflow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l06_rpcTensorNbytes_non_overflow

/-- info: 'LlamaCppCodeCert.Proofs.l07_quantBlock_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l07_quantBlock_sound

/-- info: 'LlamaCppCodeCert.Proofs.l07_quantBlock_exact_block_reconstruct' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l07_quantBlock_exact_block_reconstruct

/-- info: 'LlamaCppCodeCert.Proofs.l07_quantBlock_abstract_sign_and_row_mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l07_quantBlock_abstract_sign_and_row_mono

/-- info: 'LlamaCppCodeCert.Proofs.l08_tensorSpan_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l08_tensorSpan_sound

/-- info: 'LlamaCppCodeCert.Proofs.l08_tensorSpan_subwindow_in_file' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l08_tensorSpan_subwindow_in_file

/-- info: 'LlamaCppCodeCert.Proofs.l09_rpcFrameRegion_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l09_rpcFrameRegion_sound

/-- info: 'LlamaCppCodeCert.Proofs.l09_rpcFrame_header_payload_partition' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l09_rpcFrame_header_payload_partition

/-- info: 'LlamaCppCodeCert.Proofs.l10_rpcGraphDag_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l10_rpcGraphDag_sound

/-- info: 'LlamaCppCodeCert.Proofs.l10_rpcGraphDag_abstract_topo_gaps_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l10_rpcGraphDag_abstract_topo_gaps_pos

/-- info: 'LlamaCppCodeCert.Proofs.l11_vocabBounds_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l11_vocabBounds_sound

/-- info: 'LlamaCppCodeCert.Proofs.l12_mmapSpanAlign_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l12_mmapSpanAlign_sound

/-- info: 'LlamaCppCodeCert.Proofs.l12_mmapSpan_subrange_transitive_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.l12_mmapSpan_subrange_transitive_safe

/-- info: 'LlamaCppCodeCert.Proofs.master_l01_through_l12_all_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.Proofs.master_l01_through_l12_all_safe

/-- info: 'LlamaCppCodeCert.BugInjection.L01.l01_buggy_violates_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L01.l01_buggy_violates_spec

/-- info: 'LlamaCppCodeCert.BugInjection.L02.l02_buggy_violates_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L02.l02_buggy_violates_spec

/-- info: 'LlamaCppCodeCert.BugInjection.L03.l03_buggy_violates_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L03.l03_buggy_violates_spec

/-- info: 'LlamaCppCodeCert.BugInjection.L04.l04_buggy_violates_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L04.l04_buggy_violates_spec

/-- info: 'LlamaCppCodeCert.BugInjection.L05.l05_buggy_violates_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L05.l05_buggy_violates_spec

/-- info: 'LlamaCppCodeCert.BugInjection.L06.l06_buggy_violates_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L06.l06_buggy_violates_spec

/-- info: 'LlamaCppCodeCert.BugInjection.L07.l07_buggy_violates_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L07.l07_buggy_violates_spec

/-- info: 'LlamaCppCodeCert.BugInjection.L08.l08_buggy_violates_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L08.l08_buggy_violates_spec

/-- info: 'LlamaCppCodeCert.BugInjection.L09.l09_buggy_violates_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L09.l09_buggy_violates_spec

/-- info: 'LlamaCppCodeCert.BugInjection.L10.l10_buggy_violates_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L10.l10_buggy_violates_spec

/-- info: 'LlamaCppCodeCert.BugInjection.L11.l11_buggy_violates_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L11.l11_buggy_violates_spec

/-- info: 'LlamaCppCodeCert.BugInjection.L12.l12_buggy_violates_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LlamaCppCodeCert.BugInjection.L12.l12_buggy_violates_spec
