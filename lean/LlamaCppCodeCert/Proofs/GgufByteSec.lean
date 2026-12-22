/-
  LlamaCppCodeCert.Proofs.GgufByteSec — Pillar 6 (`ConstellationCore.ByteSec`) Soundness Proofs
  Covers L01 (GGUF Header), L02 (GGUF Strings), L03 (GGUF Arrays), L08 (GGUF Tensor Offsets),
  L09 (GGML-RPC Framing & Region), and L11 (Vocab Loader & Token-to-Piece Bounds).
  Pure Init-only Lean 4.37.0 · Axiom ceiling: strictly <= {propext} (0 Classical.choice, 0 Quot.sound, 0 sorryAx).
-/
import Vendor.ConstellationCoreSingle
import LlamaCppCodeCert.Spec.SecuritySpec
import LlamaCppCodeCert.Spec.GgufModel
import LlamaCppCodeCert.Spec.RpcLoaderModel

namespace LlamaCppCodeCert.Proofs

open ConstellationCore.ByteSec
open LlamaCppCodeCert.Spec
open LlamaCppCodeCert.Spec.Gguf
open LlamaCppCodeCert.Spec.RpcLoader

/-! ### Internal Constructive Boolean & Arithmetic Helpers (Zero Axioms) -/

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => exact Bool.noConfusion h

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => exact Bool.noConfusion h

private theorem bool_eq_false_of_not_true {b : Bool} (h : b = true → False) : b = false := by
  cases b with
  | false => rfl
  | true => exact False.elim (h rfl)

private theorem nat_mul_le_of_le_div {a b m : Nat} (h : a ≤ m / b) : a * b ≤ m :=
  Nat.le_trans (Nat.mul_le_mul_right b h) (Nat.div_mul_le_self m b)

/-! ### L01: GGUF Header Count Ceiling & Allocation Multiplication Safety (`ByteSec`) -/

/-- L01-1: `ggufHeaderAccept` enforces Tier-1 `ggufHeaderSafe` via `ByteSec.sliceInBounds_iff`. -/
theorem l01_ggufHeader_sound (inp : GgufHeaderInput) :
    ggufHeaderSafe inp.fileLen inp.version inp.nTensors inp.nKv
      inp.tensorInfoSize inp.kvSize inp.sizeMax (ggufHeaderAccept inp) := by
  intro hacc
  unfold ggufHeaderAccept at hacc
  have h10 := bool_and_left hacc
  have hKvDiv : inp.nKv.toNat ≤ inp.sizeMax / inp.kvSize := of_decide_eq_true (bool_and_right hacc)
  have h9 := bool_and_left h10
  have hKvNn : (0 : Int) ≤ inp.nKv := of_decide_eq_true (bool_and_right h10)
  have h8 := bool_and_left h9
  have hTenDiv : inp.nTensors.toNat ≤ inp.sizeMax / inp.tensorInfoSize := of_decide_eq_true (bool_and_right h9)
  have h7 := bool_and_left h8
  have hTenNn : (0 : Int) ≤ inp.nTensors := of_decide_eq_true (bool_and_right h8)
  have h6 := bool_and_left h7
  have h5 := bool_and_left h6
  have h4 := bool_and_left h5
  have hVerBand : ggufVersionMin ≤ inp.version ∧ inp.version ≤ ggufVersionMax :=
    of_decide_eq_true (bool_and_right h5)
  have h3 := bool_and_left h4
  have h2 := bool_and_left h3
  have h1 := bool_and_left h2
  have hWin : noOverflowWindow 0 ggufHeaderMinBytes inp.fileLen :=
    (sliceInBounds_iff 0 ggufHeaderMinBytes inp.fileLen).mp h1
  have hLen : 24 ≤ inp.fileLen := hWin.2.1
  have hVer : inp.version = 2 ∨ inp.version = 3 := by
    have hlo : 2 ≤ inp.version := hVerBand.1
    have hhi : inp.version ≤ 3 := hVerBand.2
    cases hle : Nat.lt_or_eq_of_le hlo with
    | inr h2eq => exact Or.inl h2eq.symm
    | inl hgt2 =>
      have hge3 : 3 ≤ inp.version := hgt2
      exact Or.inr (Nat.le_antisymm hhi hge3)
  exact ⟨hLen, hVer, hTenNn, nat_mul_le_of_le_div hTenDiv, hKvNn, nat_mul_le_of_le_div hKvDiv⟩

/-- L01-2: Truncated GGUF files (`< 24` header bytes) are unconditionally rejected. -/
theorem l01_ggufHeader_rejects_short_file (inp : GgufHeaderInput) (hshort : inp.fileLen < 24) :
    ggufHeaderAccept inp = false := by
  apply bool_eq_false_of_not_true
  intro hacc
  have hsafe := l01_ggufHeader_sound inp hacc
  exact Nat.not_le.mpr hshort hsafe.1

/-- L01-3: Legacy GGUFv0 and GGUFv1 headers are rejected (`gguf.cpp` L476-496). -/
theorem l01_ggufHeader_rejects_v1_and_v0 (inp : GgufHeaderInput) (hver : inp.version ≤ 1) :
    ggufHeaderAccept inp = false := by
  apply bool_eq_false_of_not_true
  intro hacc
  have hsafe := l01_ggufHeader_sound inp hacc
  cases hsafe.2.1 with
  | inl h2 =>
    rw [h2] at hver
    exact Nat.not_le.mpr (by decide : 1 < 2) hver
  | inr h3 =>
    rw [h3] at hver
    exact Nat.not_le.mpr (by decide : 1 < 3) hver

/-- L01-4: Negative `n_tensors` or `n_kv` counts are rejected (`gguf.cpp` L508, L519). -/
theorem l01_ggufHeader_rejects_negative_counts (inp : GgufHeaderInput)
    (hneg : inp.nTensors < 0 ∨ inp.nKv < 0) :
    ggufHeaderAccept inp = false := by
  apply bool_eq_false_of_not_true
  intro hacc
  have hsafe := l01_ggufHeader_sound inp hacc
  cases hneg with
  | inl ht => exact Int.not_lt.mpr hsafe.2.2.1 ht
  | inr hk => exact Int.not_lt.mpr hsafe.2.2.2.2.1 hk

/-! ### L02: GGUF String Length, Remaining-Bytes Window & Key NUL-Byte Safety (`ByteSec`) -/

/-- L02-1: `ggufStrAccept` enforces Tier-1 `ggufStrSafe` using `ByteSec.sliceInBounds_iff`,
    `ByteSec.frameBoundOk_sound`, and `ByteSec.noNullBytes_sound`. -/
theorem l02_ggufStr_sound (inp : GgufStrInput) :
    ggufStrSafe inp.curOff inp.strLen inp.fileLen inp.isKey inp.bytes (ggufStrAccept inp) := by
  intro hacc
  unfold ggufStrAccept at hacc
  have h4 := bool_and_left hacc
  have hKeyOk := bool_and_right h4
  have h3 := bool_and_left h4
  have hPayOk := bool_and_right h3
  have h2 := bool_and_left h3
  have hMaxOk := bool_and_right h2
  have hPayWin : noOverflowWindow (inp.curOff + 8) inp.strLen inp.fileLen :=
    (sliceInBounds_iff (inp.curOff + 8) inp.strLen inp.fileLen).mp hPayOk
  have hMaxBound := frameBoundOk_sound inp.strLen inp.strLen ggufMaxStringLength hMaxOk
  refine ⟨hPayWin.2.2, hMaxBound.2.1, ?_⟩
  intro hisKey
  rw [hisKey] at hKeyOk
  have hk1 := bool_and_left hKeyOk
  have hNoNul : noNullBytes inp.bytes = true := bool_and_right hKeyOk
  have hPos : 0 < inp.strLen := of_decide_eq_true (bool_and_left hk1)
  exact ⟨hPos, noNullBytes_sound inp.bytes hNoNul⟩

/-- L02-2: Every accepted GGUF string record (8-byte length prefix + payload) fits as a single
    contiguous window `[curOff, curOff + 8 + strLen)` inside `fileLen`. -/
theorem l02_ggufStr_subwindow_contained (inp : GgufStrInput) (hacc : ggufStrAccept inp = true) :
    sliceInBounds inp.curOff (8 + inp.strLen) inp.fileLen = true := by
  have hsafe := l02_ggufStr_sound inp hacc
  have hsum : inp.curOff + (8 + inp.strLen) ≤ inp.fileLen := by
    rw [← Nat.add_assoc]
    exact hsafe.1
  exact (sliceInBounds_iff inp.curOff (8 + inp.strLen) inp.fileLen).mpr
    ⟨Nat.le_trans (Nat.le_add_right inp.curOff (8 + inp.strLen)) hsum,
     Nat.le_trans (Nat.le_add_left (8 + inp.strLen) inp.curOff) hsum,
     hsum⟩

/-- L02-3: Any GGUF metadata key containing an embedded NUL byte (`0x00`) is rejected (`gguf.cpp` L557). -/
theorem l02_ggufStr_key_rejects_nul_byte (inp : GgufStrInput)
    (hkey : inp.isKey = true) (hnul : (0 : Nat) ∈ inp.bytes) :
    ggufStrAccept inp = false := by
  apply bool_eq_false_of_not_true
  intro hacc
  have hsafe := l02_ggufStr_sound inp hacc
  exact (hsafe.2.2 hkey).2 0 hnul rfl

/-- L02-4: Accepted tensor names strictly satisfy `strLen < GGML_MAX_NAME (64)` and contain no NUL bytes. -/
theorem l02_ggufStr_tensorName_bounded (inp : GgufStrInput)
    (hacc : ggufStrAccept inp = true) (htn : inp.isTensorName = true) :
    inp.strLen < 64 ∧ ∀ b, b ∈ inp.bytes → b ≠ 0 := by
  unfold ggufStrAccept at hacc
  have hNameOk := bool_and_right hacc
  rw [htn] at hNameOk
  have hn1 := bool_and_left hNameOk
  have hNoNul := bool_and_right hNameOk
  have hLt : inp.strLen < ggmlMaxName := of_decide_eq_true (bool_and_left hn1)
  exact ⟨hLt, noNullBytes_sound inp.bytes hNoNul⟩

/-! ### L03: GGUF Array Element Ceiling, Non-Nested Type & Wire-Bytes Safety (`ByteSec`) -/

/-- L03-1: `ggufArrayAccept` enforces Tier-1 `ggufArraySafe` via `ByteSec.frameBoundOk_sound`
    and `ByteSec.sliceInBounds_iff`. -/
theorem l03_ggufArray_sound (inp : GgufArrayInput) :
    ggufArraySafe inp.elemType inp.n (ggufWireElemSize inp.elemType)
      inp.nbytesRemain inp.sizeMax (ggufArrayAccept inp) := by
  intro hacc
  unfold ggufArrayAccept at hacc
  have h5 := bool_and_left hacc
  have hRemWin : noOverflowWindow 0 (inp.n * ggufWireElemSize inp.elemType) inp.nbytesRemain :=
    (sliceInBounds_iff 0 (inp.n * ggufWireElemSize inp.elemType) inp.nbytesRemain).mp (bool_and_right hacc)
  have h4 := bool_and_left h5
  have hDiv : inp.n ≤ inp.sizeMax / ggufWireElemSize inp.elemType := of_decide_eq_true (bool_and_right h5)
  have h3 := bool_and_left h4
  have hFrame := frameBoundOk_sound inp.n inp.n ggufMaxArrayElements (bool_and_right h4)
  have h2 := bool_and_left h3
  have hEszPos : 0 < ggufWireElemSize inp.elemType := of_decide_eq_true (bool_and_right h3)
  have hNotArr : inp.elemType ≠ ggufTypeArray := of_decide_eq_true (bool_and_right h2)
  have hTypeLt : inp.elemType < ggufTypeCount := of_decide_eq_true (bool_and_left h2)
  exact ⟨hTypeLt, hNotArr, hEszPos, hFrame.2.1, nat_mul_le_of_le_div hDiv, hRemWin.2.1⟩

/-- L03-2: Nested `GGUF_TYPE_ARRAY` (`elemType = 9`) is unconditionally rejected (`gguf.cpp` L592). -/
theorem l03_ggufArray_rejects_nested_array (inp : GgufArrayInput) (hnest : inp.elemType = ggufTypeArray) :
    ggufArrayAccept inp = false := by
  apply bool_eq_false_of_not_true
  intro hacc
  have hsafe := l03_ggufArray_sound inp hacc
  exact hsafe.2.1 hnest

/-- L03-3: Prefix/suffix split of an accepted GGUF array at any index `k ≤ n` stays in bounds
    via `ByteSec.prefix_suffix_partition_safe`. -/
theorem l03_ggufArray_prefix_slice_safe (inp : GgufArrayInput) (k : Nat)
    (hacc : ggufArrayAccept inp = true) (hk : k ≤ inp.n) :
    sliceInBounds 0 (k * ggufWireElemSize inp.elemType) inp.nbytesRemain = true ∧
    sliceInBounds (k * ggufWireElemSize inp.elemType)
      ((inp.n - k) * ggufWireElemSize inp.elemType) inp.nbytesRemain = true := by
  unfold ggufArrayAccept at hacc
  have hWin : sliceInBounds 0 (inp.n * ggufWireElemSize inp.elemType) inp.nbytesRemain = true :=
    bool_and_right hacc
  have hSplit : k * ggufWireElemSize inp.elemType ≤ inp.n * ggufWireElemSize inp.elemType :=
    Nat.mul_le_mul_right (ggufWireElemSize inp.elemType) hk
  have hPart := prefix_suffix_partition_safe 0 (inp.n * ggufWireElemSize inp.elemType)
    inp.nbytesRemain (k * ggufWireElemSize inp.elemType) hWin hSplit
  have hSub : inp.n * ggufWireElemSize inp.elemType - k * ggufWireElemSize inp.elemType =
      (inp.n - k) * ggufWireElemSize inp.elemType :=
    (Nat.sub_mul inp.n k (ggufWireElemSize inp.elemType)).symm
  have hRight : sliceInBounds (k * ggufWireElemSize inp.elemType)
      ((inp.n - k) * ggufWireElemSize inp.elemType) inp.nbytesRemain = true := by
    have hr := hPart.2
    rw [Nat.zero_add, hSub] at hr
    exact hr
  exact ⟨hPart.1, hRight⟩

/-! ### L08: GGUF Tensor Data-Section Containment & Non-Overlap (`ByteSec.subwindow_safe`) -/

/-- L08-1: `tensorSpanAccept` guarantees the tensor subwindow lies strictly within the file via
    `ByteSec.subwindow_safe`. -/
theorem l08_tensorSpan_subwindow_in_file (inp : TensorSpanInput) (hacc : tensorSpanAccept inp = true) :
    sliceInBounds (inp.dataOff + inp.tensorOff) inp.tensorBytes inp.fileSize = true := by
  unfold tensorSpanAccept at hacc
  have hSubWin : sliceInBounds inp.tensorOff inp.tensorBytes inp.dataSize = true := bool_and_right hacc
  have h3 := bool_and_left hacc
  have hDataWin : sliceInBounds inp.dataOff inp.dataSize inp.fileSize = true := bool_and_right h3
  exact subwindow_safe inp.dataOff inp.dataSize inp.fileSize inp.tensorOff inp.tensorBytes hDataWin hSubWin

/-- L08-2: `tensorSpanAccept` enforces Tier-1 `tensorSpanSafe` via `ByteSec.subwindow_safe`
    and `ByteSec.sliceInBounds_iff`. -/
theorem l08_tensorSpan_sound (inp : TensorSpanInput) :
    tensorSpanSafe inp.dataOff inp.dataSize inp.fileSize inp.tensorOff inp.tensorBytes inp.expectedOff
      (tensorSpanAccept inp) := by
  intro hacc
  have hFileWin := (sliceInBounds_iff (inp.dataOff + inp.tensorOff) inp.tensorBytes inp.fileSize).mp
    (l08_tensorSpan_subwindow_in_file inp hacc)
  unfold tensorSpanAccept at hacc
  have hSubWin := (sliceInBounds_iff inp.tensorOff inp.tensorBytes inp.dataSize).mp (bool_and_right hacc)
  have h3 := bool_and_left hacc
  have h2 := bool_and_left h3
  have hExp : inp.tensorOff = inp.expectedOff := of_decide_eq_true (bool_and_left h2)
  exact ⟨hExp, hFileWin.2.2, hSubWin.2.2⟩

private theorem isPow2Fuel_pos (fuel a : Nat) (h : isPow2Fuel fuel a = true) : 0 < a := by
  cases fuel with
  | zero =>
    have h1 : a = 1 := of_decide_eq_true h
    rw [h1]
    exact Nat.zero_lt_one
  | succ f =>
    unfold isPow2Fuel at h
    split at h
    · rename_i h1
      rw [h1]
      exact Nat.zero_lt_one
    · split at h
      · exact Bool.noConfusion h
      · rename_i hne0
        exact Nat.pos_of_ne_zero hne0

/-- L08-3: Sequential `GGML_PAD` advancement guarantees adjacent tensors are non-overlapping
    (`curOff + tensorBytes ≤ nextExpectedTensorOff curOff tensorBytes align`). -/
theorem l08_adjacent_tensors_disjoint (curOff tensorBytes align : Nat)
    (hpow : isPow2Nat align = true) :
    curOff + tensorBytes ≤ nextExpectedTensorOff curOff tensorBytes align := by
  have hpos : 0 < align := isPow2Fuel_pos 64 align hpow
  have hne : align ≠ 0 := Nat.ne_of_gt hpos
  unfold nextExpectedTensorOff ggmlPad
  have hpadEq : (if align = 0 then tensorBytes else ((tensorBytes + align - 1) / align) * align) =
      ((tensorBytes + align - 1) / align) * align := by
    split
    · exact False.elim (hne ‹_›)
    · rfl
  rw [hpadEq]
  have hpad : tensorBytes ≤ ((tensorBytes + align - 1) / align) * align := by
    have hmodlt : (tensorBytes + align - 1) % align < align := Nat.mod_lt _ hpos
    have hmodle : (tensorBytes + align - 1) % align ≤ align - 1 := Nat.le_sub_one_of_lt hmodlt
    have h1 : tensorBytes + (align - 1) =
        align * ((tensorBytes + align - 1) / align) + (tensorBytes + align - 1) % align :=
      Eq.trans (Nat.add_sub_assoc hpos tensorBytes).symm
        (Nat.div_add_mod (tensorBytes + align - 1) align).symm
    have h2 : tensorBytes + (align - 1) ≤ align * ((tensorBytes + align - 1) / align) + (align - 1) := by
      rw [h1]
      exact Nat.add_le_add_left hmodle _
    have h3 : tensorBytes ≤ align * ((tensorBytes + align - 1) / align) := Nat.le_of_add_le_add_right h2
    rw [Nat.mul_comm]
    exact h3
  exact Nat.add_le_add_left hpad curOff

/-! ### L09: GGML-RPC Packet Framing & `rpc_check_region` Offset+Span Safety (`ByteSec`) -/

/-- L09-1: `rpcFrameRegionAccept` enforces Tier-1 `rpcFrameRegionSafe` via
    `ByteSec.frameBoundOk_sound` and `ByteSec.sliceInBounds_iff`. -/
theorem l09_rpcFrameRegion_sound (inp : RpcFrameRegionInput) :
    rpcFrameRegionSafe inp.inputSize inp.hdrSize inp.maxFrame inp.offset inp.size
      inp.nCopies inp.stride inp.tensorNbytes inp.tensorValid (rpcFrameRegionAccept inp) := by
  intro hacc
  unfold rpcFrameRegionAccept at hacc
  have h4 := bool_and_left hacc
  have hRegWin := (sliceInBounds_iff inp.offset ((inp.nCopies - 1) * inp.stride + inp.size) inp.tensorNbytes).mp
    (bool_and_right hacc)
  have h3 := bool_and_left h4
  have hStrideOk := bool_and_right h4
  have h2 := bool_and_left h3
  have hCopiesPos : 0 < inp.nCopies := of_decide_eq_true (bool_and_right h3)
  have hFrame := frameBoundOk_sound inp.inputSize inp.hdrSize inp.maxFrame (bool_and_right h2)
  have hValid : inp.tensorValid = true := bool_and_left h2
  refine ⟨hValid, hFrame.1, hFrame.2.1, hCopiesPos, ?_, hRegWin.2.2⟩
  intro hgt1
  have hStrPos : (if 1 < inp.nCopies then
      decide (inp.size ≤ inp.stride) &&
      (if 0 < inp.stride then
        decide (inp.size ≤ inp.sizeMax) &&
        decide (inp.nCopies - 1 ≤ (inp.sizeMax - inp.size) / inp.stride)
       else true)
    else true) =
      (decide (inp.size ≤ inp.stride) &&
      (if 0 < inp.stride then
        decide (inp.size ≤ inp.sizeMax) &&
        decide (inp.nCopies - 1 ≤ (inp.sizeMax - inp.size) / inp.stride)
       else true)) := by
    split
    · rfl
    · exact False.elim (‹¬ 1 < inp.nCopies› hgt1)
  rw [hStrPos] at hStrideOk
  exact of_decide_eq_true (bool_and_left hStrideOk)

/-- L09-2: Every accepted RPC packet partitions cleanly into `[0, hdrSize)` header prefix and
    `[hdrSize, inputSize)` payload suffix inside `maxFrame` via `ByteSec.prefix_suffix_partition_safe`. -/
theorem l09_rpcFrame_header_payload_partition (inp : RpcFrameRegionInput)
    (hacc : rpcFrameRegionAccept inp = true) :
    sliceInBounds 0 inp.hdrSize inp.maxFrame = true ∧
    sliceInBounds inp.hdrSize (inp.inputSize - inp.hdrSize) inp.maxFrame = true := by
  have hsafe := l09_rpcFrameRegion_sound inp hacc
  have hFrameWin : sliceInBounds 0 inp.inputSize inp.maxFrame = true :=
    (sliceInBounds_iff 0 inp.inputSize inp.maxFrame).mpr
      ⟨Nat.zero_le inp.maxFrame, hsafe.2.2.1, by rw [Nat.zero_add]; exact hsafe.2.2.1⟩
  have hPart := prefix_suffix_partition_safe 0 inp.inputSize inp.maxFrame inp.hdrSize hFrameWin hsafe.2.1
  have hSuf : sliceInBounds inp.hdrSize (inp.inputSize - inp.hdrSize) inp.maxFrame = true := by
    have hr := hPart.2
    rw [Nat.zero_add] at hr
    exact hr
  exact ⟨hPart.1, hSuf⟩

/-- L09-3: Overlapping 2D RPC regions (`n_copies > 1 ∧ stride < size`) are rejected (`ggml-rpc.cpp` L1557). -/
theorem l09_rpcRegion_rejects_overlapping_2d (inp : RpcFrameRegionInput)
    (hgt1 : 1 < inp.nCopies) (hov : inp.stride < inp.size) :
    rpcFrameRegionAccept inp = false := by
  apply bool_eq_false_of_not_true
  intro hacc
  have hsafe := l09_rpcFrameRegion_sound inp hacc
  exact Nat.not_le.mpr hov (hsafe.2.2.2.2.1 hgt1)

/-! ### L11: Vocab Loader Array Length Parity & Token-to-Piece Bounds (`ByteSec`) -/

/-- L11-1: `vocabBoundsAccept` enforces Tier-1 `vocabBoundsSafe` via `ByteSec.sliceInBounds_iff`. -/
theorem l11_vocabBounds_sound (inp : VocabBoundsInput) :
    vocabBoundsSafe inp.nTokens inp.nScores inp.nToktypes inp.pieceLen inp.lstrip
      inp.token inp.bufLen inp.hasScores inp.hasToktypes (vocabBoundsAccept inp) := by
  intro hacc
  unfold vocabBoundsAccept at hacc
  have h4 := bool_and_left hacc
  have hBufOk := bool_and_right hacc
  have h3 := bool_and_left h4
  have hPieceLt : inp.pieceLen < int32MaxNat := of_decide_eq_true (bool_and_right h4)
  have h2 := bool_and_left h3
  have hTokOk := bool_and_right h3
  have hScoresOk := bool_and_left h2
  have hTypesOk := bool_and_right h2
  have hBufNn : (0 : Int) ≤ inp.bufLen := of_decide_eq_true (bool_and_left hBufOk)
  have hBufWin := (sliceInBounds_iff 0 (inp.pieceLen - Nat.min inp.lstrip inp.pieceLen) inp.bufLen.toNat).mp
    (bool_and_right hBufOk)
  have hTokNn : (0 : Int) ≤ inp.token := of_decide_eq_true (bool_and_left hTokOk)
  have hTokLt : inp.token.toNat < inp.nTokens := of_decide_eq_true (bool_and_right hTokOk)
  refine ⟨?_, ?_, hTokNn, hTokLt, hPieceLt, hBufNn, hBufWin.2.1⟩
  · intro hs
    rw [hs] at hScoresOk
    exact of_decide_eq_true hScoresOk
  · intro ht
    rw [ht] at hTypesOk
    exact of_decide_eq_true hTypesOk

/-- L11-2: `lstrip` splits the token piece `[0, pieceLen)` into stripped prefix `[0, skip)`
    and copied suffix `[skip, pieceLen)` via `ByteSec.prefix_suffix_partition_safe`. -/
theorem l11_vocab_lstrip_partition_safe (inp : VocabBoundsInput) (_hacc : vocabBoundsAccept inp = true) :
    sliceInBounds 0 (Nat.min inp.lstrip inp.pieceLen) inp.pieceLen = true ∧
    sliceInBounds (Nat.min inp.lstrip inp.pieceLen)
      (inp.pieceLen - Nat.min inp.lstrip inp.pieceLen) inp.pieceLen = true := by
  have hWhole : sliceInBounds 0 inp.pieceLen inp.pieceLen = true :=
    (sliceInBounds_iff 0 inp.pieceLen inp.pieceLen).mpr
      ⟨Nat.zero_le inp.pieceLen, Nat.le_refl inp.pieceLen, by rw [Nat.zero_add]; exact Nat.le_refl inp.pieceLen⟩
  have hSplit : Nat.min inp.lstrip inp.pieceLen ≤ inp.pieceLen := Nat.min_le_right inp.lstrip inp.pieceLen
  have hPart := prefix_suffix_partition_safe 0 inp.pieceLen inp.pieceLen
    (Nat.min inp.lstrip inp.pieceLen) hWhole hSplit
  have hSuf : sliceInBounds (Nat.min inp.lstrip inp.pieceLen)
      (inp.pieceLen - Nat.min inp.lstrip inp.pieceLen) inp.pieceLen = true := by
    have hr := hPart.2
    rw [Nat.zero_add] at hr
    exact hr
  exact ⟨hPart.1, hSuf⟩

/-- L11-3: Truncated `scores` arrays (`n_scores < n_tokens`) or negative token IDs are rejected
    (`llama-vocab.cpp` L3176, L4457). -/
theorem l11_vocab_rejects_short_scores_or_neg_token (inp : VocabBoundsInput)
    (hbad : (inp.hasScores = true ∧ inp.nScores < inp.nTokens) ∨ inp.token < 0) :
    vocabBoundsAccept inp = false := by
  apply bool_eq_false_of_not_true
  intro hacc
  have hsafe := l11_vocabBounds_sound inp hacc
  cases hbad with
  | inl hs => exact Nat.not_le.mpr hs.2 (hsafe.1 hs.1)
  | inr ht => exact Int.not_lt.mpr hsafe.2.2.1 ht

end LlamaCppCodeCert.Proofs
