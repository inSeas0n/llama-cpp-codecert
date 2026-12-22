/-
  LlamaCppCodeCert.Spec.RpcLoaderModel — Tier-2 Executable RPC, Vocab & Model-Loader Models (L09, L10, L11, L12)
  Faithfully mirrors upstream ggml-org/llama.cpp commit 5ceda6d:
    - ggml/src/ggml-rpc/ggml-rpc.cpp: rpc_check_region L1550-1570, rpc_op_has_client_pointers L1587-1597,
      rpc_check_node L1599-1616, deserialize_tensors L1759-1805, deserialize_tensor L1981-2033, set_tensor L2091-2105
    - src/llama-vocab.cpp: load L3163-3198, token_to_piece L4431-4457
    - src/llama-model-loader.h: llama_tensor_weight L38-48
    - src/llama-model-loader.cpp: alignment L782-786, load_data_range L1718-1725, load_all_data L1898-1903
-/
import Vendor.ConstellationCoreSingle

namespace LlamaCppCodeCert.Spec.RpcLoader

open ConstellationCore.ByteSec

def ggmlOpCount : Nat := 101             -- ggml-rpc.h:14
def ggmlOpMapCustom1 : Nat := 90         -- ggml.h:423
def ggmlOpMapCustom2 : Nat := 91         -- ggml.h:424
def ggmlOpMapCustom3 : Nat := 92         -- ggml.h:425
def ggmlOpCustom : Nat := 93             -- ggml.h:427
def int32MaxNat : Nat := 2147483647      -- INT32_MAX (llama-vocab.cpp:4432)
def rpcSizeMax : Nat := 18446744073709551615

/-! ### L09: GGML-RPC Packet Framing & `rpc_check_region` Offset+Span Guard (`ggml-rpc.cpp` L1550-1570, L2095-2105) -/

structure RpcFrameRegionInput where
  inputSize : Nat
  hdrSize : Nat
  maxFrame : Nat
  offset : Nat
  size : Nat
  nCopies : Nat
  stride : Nat
  tensorNbytes : Nat
  tensorValid : Bool
  sizeMax : Nat
  deriving DecidableEq, Repr

/-- Mirrors `set_tensor` header framing (`input_size >= sizeof(request)`) and `rpc_check_region`
    (`n_copies > 0`, non-overlap `stride >= size`, span overflow check, and `offset + span <= nbytes`). -/
def rpcFrameRegionAccept (inp : RpcFrameRegionInput) : Bool :=
  let frameOk := frameBoundOk inp.inputSize inp.hdrSize inp.maxFrame
  let copiesOk := decide (0 < inp.nCopies)
  let strideOk :=
    if 1 < inp.nCopies then
      decide (inp.size ≤ inp.stride) &&
      (if 0 < inp.stride then
        decide (inp.size ≤ inp.sizeMax) &&
        decide (inp.nCopies - 1 ≤ (inp.sizeMax - inp.size) / inp.stride)
       else true)
    else
      true
  let span := (inp.nCopies - 1) * inp.stride + inp.size
  let regionOk := sliceInBounds inp.offset span inp.tensorNbytes
  inp.tensorValid && frameOk && copiesOk && strideOk && regionOk

/-! ### L10: GGML-RPC Graph Deserialization DAG, Op Bounds & Null-Deref Guard (`ggml-rpc.cpp` L1587-1616, L1759-1804, L1981-2018) -/

/-- Mirrors `rpc_op_has_client_pointers` (`ggml-rpc.cpp` L1587-1597). -/
def rpcOpHasClientPtrs (opId : Nat) : Bool :=
  decide (opId = ggmlOpMapCustom1 ∨ opId = ggmlOpMapCustom2 ∨ opId = ggmlOpMapCustom3 ∨ opId = ggmlOpCustom)

structure RpcGraphNodeInput where
  id : Nat
  opId : Nat
  curIdx : Nat
  nTensors : Nat
  srcIdx : Nat
  hasBuf : Bool
  hasData : Bool
  hasSrc : Bool
  isDuplicateId : Bool
  deriving DecidableEq, Repr

/-- Mirrors `deserialize_tensor` + `deserialize_tensors` + `rpc_check_node` guards:
    non-zero unique id, valid op without client pointers, no dangling data pointer without buffer,
    and strict topological ordering `srcIdx < curIdx < nTensors`. -/
def rpcGraphDagAccept (inp : RpcGraphNodeInput) : Bool :=
  decide (0 < inp.id) &&
  !inp.isDuplicateId &&
  decide (inp.opId < ggmlOpCount) &&
  !rpcOpHasClientPtrs inp.opId &&
  !(inp.hasData && !inp.hasBuf) &&
  decide (inp.curIdx < inp.nTensors) &&
  (if inp.hasSrc then decide (inp.srcIdx < inp.curIdx) else true)

/-! ### L11: Vocab Loader Array Length Parity & Token-ID / Output Buffer Bounds (`llama-vocab.cpp` L3175-3197, L4432-4457) -/

structure VocabBoundsInput where
  nTokens : Nat
  nScores : Nat
  nToktypes : Nat
  hasScores : Bool
  hasToktypes : Bool
  token : Int
  pieceLen : Nat
  lstrip : Nat
  bufLen : Int
  deriving DecidableEq, Repr

/-- Mirrors `llama_vocab::impl::load` (`n_scores >= n_tokens`, `n_toktypes >= n_tokens`) and
    `llama_vocab::impl::token_to_piece` (`0 <= token < n_tokens`, `size < INT32_MAX`,
    `lstrip` prefix/suffix partition, and `length >= size` before `memcpy`). -/
def vocabBoundsAccept (inp : VocabBoundsInput) : Bool :=
  let scoresOk := if inp.hasScores then decide (inp.nTokens ≤ inp.nScores) else true
  let typesOk := if inp.hasToktypes then decide (inp.nTokens ≤ inp.nToktypes) else true
  let tokenOk := decide (0 ≤ inp.token) && decide (inp.token.toNat < inp.nTokens)
  let pieceOk := decide (inp.pieceLen < int32MaxNat)
  let skip := Nat.min inp.lstrip inp.pieceLen
  let copyLen := inp.pieceLen - skip
  let bufOk := decide (0 ≤ inp.bufLen) && sliceInBounds 0 copyLen inp.bufLen.toNat
  scoresOk && typesOk && tokenOk && pieceOk && bufOk

/-! ### L12: Model Loader Mmap Alignment, Span Containment & Lazy Sub-Range Guard (`llama-model-loader.h` L44-47, `llama-model-loader.cpp` L782-786, L1719, L1899) -/

structure MmapSpanAlignInput where
  dataOff : Nat
  tensorOff : Nat
  tensorBytes : Nat
  rangeOff : Nat
  rangeSize : Nat
  mmapSize : Nat
  fileSize : Nat
  tensorAlign : Nat
  useMmap : Bool
  deriving DecidableEq, Repr

/-- Mirrors `llama-model-loader.cpp` L782-786 (`data_offset % tensor_align == 0` under mmap),
    `llama_tensor_weight` L44-47 + `load_all_data` L1899 (`dataOff + tensorOff + tensorBytes <= mmapSize <= fileSize`),
    and `load_data_range` L1719 (`rangeOff + rangeSize <= tensorBytes`). -/
def mmapSpanAlignAccept (inp : MmapSpanAlignInput) : Bool :=
  let alignOk := if inp.useMmap then decide (0 < inp.tensorAlign) && decide (inp.dataOff % inp.tensorAlign = 0) else true
  let mapBoundsOk := decide (inp.mmapSize ≤ inp.fileSize)
  let weightOff := inp.dataOff + inp.tensorOff
  let weightOk := sliceInBounds weightOff inp.tensorBytes inp.mmapSize
  let subRangeOk := sliceInBounds inp.rangeOff inp.rangeSize inp.tensorBytes
  alignOk && mapBoundsOk && weightOk && subRangeOk

end LlamaCppCodeCert.Spec.RpcLoader
