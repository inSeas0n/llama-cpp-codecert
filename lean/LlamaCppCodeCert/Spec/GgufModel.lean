/-
  LlamaCppCodeCert.Spec.GgufModel — Tier-2 Executable GGUF Models (L01, L02, L03, L04, L08)
  Faithfully mirrors upstream ggml-org/llama.cpp commit 5ceda6d:
    - ggml/src/gguf.cpp: gguf_reader::read(std::string&), gguf_reader::read(std::vector<T>&, size_t),
      gguf_init_from_reader (header L448-526, KV keys L553-598, alignment L616-622, data section L777-815)
    - ggml/include/gguf.h: GGUF_MAGIC, GGUF_VERSION, GGUF_DEFAULT_ALIGNMENT, enum gguf_type
-/
import Vendor.ConstellationCoreSingle

namespace LlamaCppCodeCert.Spec.Gguf

open ConstellationCore.ByteSec

/-! ### Exact Upstream Constants (5ceda6d, 64-bit LP64/LLP64) -/

def ggufMagicBytes : List Nat := [71, 71, 85, 70] -- "GGUF"
def ggufVersionMin : Nat := 2
def ggufVersionMax : Nat := 3
def ggufHeaderMinBytes : Nat := 24
def ggufMaxStringLength : Nat := 1073741824       -- 1024 * 1024 * 1024 (gguf.cpp:20)
def ggufMaxArrayElements : Nat := 1073741824      -- 1024 * 1024 * 1024 (gguf.cpp:21)
def ggufDefaultAlignment : Nat := 32              -- gguf.h:47
def ggufTypeCount : Nat := 13                     -- gguf.h:68
def ggufTypeString : Nat := 8                     -- gguf.h:63
def ggufTypeArray : Nat := 9                      -- gguf.h:64
def ggmlMaxName : Nat := 64                       -- ggml.h:56
def u64SizeMax : Nat := 18446744073709551615      -- UINT64_MAX / 64-bit SIZE_MAX
def defaultTensorInfoSize : Nat := 384            -- sizeof(gguf_tensor_info) reference
def defaultGgufKvSize : Nat := 88                 -- sizeof(gguf_kv) reference

/-! ### L01: GGUF Header Count Ceiling & Allocation Multiplication Guard (`gguf.cpp` L448-526) -/

structure GgufHeaderInput where
  magic : List Nat
  fileLen : Nat
  version : Nat
  nTensors : Int
  nKv : Int
  tensorInfoSize : Nat
  kvSize : Nat
  sizeMax : Nat
  deriving DecidableEq, Repr

/-- Mirrors `gguf_init_from_reader` magic, endian/version, and `n_tensors`/`n_kv` ceiling checks. -/
def ggufHeaderAccept (inp : GgufHeaderInput) : Bool :=
  sliceInBounds 0 ggufHeaderMinBytes inp.fileLen &&
  decide (inp.magic = ggufMagicBytes) &&
  decide (inp.version ≠ 0) &&
  decide (inp.version % 65536 ≠ 0) &&
  decide (ggufVersionMin ≤ inp.version ∧ inp.version ≤ ggufVersionMax) &&
  decide (0 < inp.tensorInfoSize) &&
  decide (0 < inp.kvSize) &&
  decide (0 ≤ inp.nTensors) &&
  decide (inp.nTensors.toNat ≤ inp.sizeMax / inp.tensorInfoSize) &&
  decide (0 ≤ inp.nKv) &&
  decide (inp.nKv.toNat ≤ inp.sizeMax / inp.kvSize)

/-! ### L02: GGUF String Length, Remaining-Bytes Window & Key NUL-Byte Guard (`gguf.cpp` L325-340, L553-560, L643-652) -/

structure GgufStrInput where
  curOff : Nat
  strLen : Nat
  fileLen : Nat
  isKey : Bool
  isTensorName : Bool
  bytes : List Nat
  deriving DecidableEq, Repr

/-- Mirrors `gguf_reader::read(std::string&)` plus key/tensor-name NUL and length checks. -/
def ggufStrAccept (inp : GgufStrInput) : Bool :=
  let prefixOk := sliceInBounds inp.curOff 8 inp.fileLen
  let maxOk := frameBoundOk inp.strLen inp.strLen ggufMaxStringLength
  let payloadOk := sliceInBounds (inp.curOff + 8) inp.strLen inp.fileLen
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
  prefixOk && maxOk && payloadOk && keyOk && nameOk

/-! ### L03: GGUF Array Element Ceiling, Non-Nested Type & Wire-Bytes Guard (`gguf.cpp` L279-298, L570-597) -/

/-- Effective wire element size used in `gguf_reader::read(std::vector<T>&, size_t)` (`gguf.cpp` L94-108, L285-296). -/
def ggufWireElemSize (elemType : Nat) : Nat :=
  match elemType with
  | 0 => 1   -- GGUF_TYPE_UINT8
  | 1 => 1   -- GGUF_TYPE_INT8
  | 2 => 2   -- GGUF_TYPE_UINT16
  | 3 => 2   -- GGUF_TYPE_INT16
  | 4 => 4   -- GGUF_TYPE_UINT32
  | 5 => 4   -- GGUF_TYPE_INT32
  | 6 => 4   -- GGUF_TYPE_FLOAT32
  | 7 => 1   -- GGUF_TYPE_BOOL (int8_t on wire)
  | 8 => 8   -- GGUF_TYPE_STRING (uint64_t length prefix per string, gguf.cpp:285)
  | 10 => 8  -- GGUF_TYPE_UINT64
  | 11 => 8  -- GGUF_TYPE_INT64
  | 12 => 8  -- GGUF_TYPE_FLOAT64
  | _ => 0   -- GGUF_TYPE_ARRAY (9) or invalid (>= 13)

structure GgufArrayInput where
  elemType : Nat
  n : Nat
  nbytesRemain : Nat
  sizeMax : Nat
  deriving DecidableEq, Repr

/-- Mirrors `gguf_init_from_reader` array type switch + `gguf_reader::read(std::vector<T>&, n)`. -/
def ggufArrayAccept (inp : GgufArrayInput) : Bool :=
  let eSz := ggufWireElemSize inp.elemType
  decide (inp.elemType < ggufTypeCount) &&
  decide (inp.elemType ≠ ggufTypeArray) &&
  decide (0 < eSz) &&
  frameBoundOk inp.n inp.n ggufMaxArrayElements &&
  decide (inp.n ≤ inp.sizeMax / eSz) &&
  sliceInBounds 0 (inp.n * eSz) inp.nbytesRemain

/-! ### L04: GGUF Power-of-Two Alignment & `GGML_PAD` Wraparound Guard (`gguf.cpp` L618, L801-814) -/

/-- Constructive structural power-of-two test (0 `Classical.choice`), equivalent to
    `a != 0 && (a & (a - 1)) == 0` for all 64-bit `uint64_t` alignments (`gguf.cpp` L618). -/
def isPow2Fuel : Nat → Nat → Bool
  | 0, a => decide (a = 1)
  | fuel + 1, a =>
    if a = 1 then true
    else if a = 0 then false
    else if a % 2 = 0 then isPow2Fuel fuel (a / 2)
    else false

/-- Power-of-two test mirroring `alignment != 0 && (alignment & (alignment - 1)) == 0` (`gguf.cpp` L618). -/
def isPow2Nat (a : Nat) : Bool :=
  isPow2Fuel 64 a

/-- Exact mathematical padding `GGML_PAD(x, align)` for positive `align` (`((x + align - 1) / align) * align`). -/
def ggmlPad (x align : Nat) : Nat :=
  if align = 0 then x else ((x + align - 1) / align) * align

structure GgufAlignPadInput where
  nbytes : Nat
  accSize : Nat
  alignment : Nat
  sizeMax : Nat
  deriving DecidableEq, Repr

/-- Mirrors `gguf.cpp` L618 (pow2 check), L801 (`nbytes <= SIZE_MAX - (alignment - 1)`), and L808 (`SIZE_MAX - ctx->size >= padded_size`). -/
def ggufAlignPadAccept (inp : GgufAlignPadInput) : Bool :=
  if isPow2Nat inp.alignment then
    let padGuard := decide (inp.alignment - 1 ≤ inp.sizeMax) &&
                    decide (inp.nbytes ≤ inp.sizeMax - (inp.alignment - 1))
    let padded := ((inp.nbytes + inp.alignment - 1) / inp.alignment) * inp.alignment
    let accGuard := decide (inp.accSize ≤ inp.sizeMax) &&
                    decide (padded ≤ inp.sizeMax - inp.accSize)
    padGuard && accGuard
  else
    false

/-! ### L08: GGUF Tensor Data-Section Offset Containment & Non-Overlap (`gguf.cpp` L788-815, `llama-model-loader.h` L44-47) -/

structure TensorSpanInput where
  dataOff : Nat
  dataSize : Nat
  fileSize : Nat
  tensorOff : Nat
  tensorBytes : Nat
  expectedOff : Nat
  alignment : Nat
  deriving DecidableEq, Repr

/-- Mirrors `gguf.cpp` L791 (`ti.offset == ctx->size`) + `llama-model-loader.h` L45 containment in `[0, fileSize)`. -/
def tensorSpanAccept (inp : TensorSpanInput) : Bool :=
  decide (inp.tensorOff = inp.expectedOff) &&
  isPow2Nat inp.alignment &&
  sliceInBounds inp.dataOff inp.dataSize inp.fileSize &&
  sliceInBounds inp.tensorOff inp.tensorBytes inp.dataSize

/-- Advances running expected offset by `GGML_PAD(tensorBytes, alignment)` as in `gguf.cpp` L807-814. -/
def nextExpectedTensorOff (curOff tensorBytes alignment : Nat) : Nat :=
  curOff + ggmlPad tensorBytes alignment

end LlamaCppCodeCert.Spec.Gguf
