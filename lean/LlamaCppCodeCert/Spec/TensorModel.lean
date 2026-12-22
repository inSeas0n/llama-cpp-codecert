/-
  LlamaCppCodeCert.Spec.TensorModel — Tier-2 Executable GGML Tensor Models (L05, L06, L07)
  Faithfully mirrors upstream ggml-org/llama.cpp commit 5ceda6d:
    - ggml/src/gguf.cpp: tensor shape L668-710, tensor type/block/nbytes L718-757
    - ggml/src/ggml.c: ggml_new_tensor_impl L1851-1864, L1914-1919
    - ggml/src/ggml-rpc/ggml-rpc.cpp: rpc_tensor_nbytes L1517-1541, deserialize_tensor L1981-2009
-/
import Vendor.ConstellationCoreSingle

namespace LlamaCppCodeCert.Spec.Tensor

def ggmlMaxDims : Nat := 4
def ggmlTypeCount : Nat := 144                 -- ggml.h:264
def int64Max : Int := 9223372036854775807      -- 2^63 - 1
def int64MaxNat : Nat := 9223372036854775807
def u64Max : Nat := 18446744073709551615       -- 2^64 - 1

/-! ### L05: 4D Tensor Dimension Product Overflow Guard (`gguf.cpp` L670-709, `ggml.c` L1852-1858) -/

structure TensorShapeInput where
  nDims : Nat
  ne0 : Int
  ne1 : Int
  ne2 : Int
  ne3 : Int
  deriving DecidableEq, Repr

/-- Exact upstream sequential division-based overflow check (`gguf.cpp` L694-703). -/
def mulStepFitsInt64 (cur : Nat) (dim : Nat) : Bool :=
  if 1 < dim then decide (cur ≤ int64MaxNat / dim) else true

/-- Mirrors `gguf.cpp` L670-709: `1 ≤ n_dims ≤ 4`, all `ne[j] ≥ 0`, and `ne[0]*ne[1]*ne[2]*ne[3] ≤ INT64_MAX`. -/
def tensorShapeAccept (inp : TensorShapeInput) : Bool :=
  if decide (1 ≤ inp.nDims ∧ inp.nDims ≤ ggmlMaxDims) &&
     decide (0 ≤ inp.ne0 ∧ inp.ne0 ≤ int64Max) &&
     decide (0 ≤ inp.ne1 ∧ inp.ne1 ≤ int64Max) &&
     decide (0 ≤ inp.ne2 ∧ inp.ne2 ≤ int64Max) &&
     decide (0 ≤ inp.ne3 ∧ inp.ne3 ≤ int64Max) then
    let n0 := inp.ne0.toNat
    let n1 := inp.ne1.toNat
    let n2 := inp.ne2.toNat
    let n3 := inp.ne3.toNat
    let ok1 := mulStepFitsInt64 n0 n1
    let p1 := n0 * n1
    let ok2 := mulStepFitsInt64 p1 n2
    let p2 := p1 * n2
    let ok3 := mulStepFitsInt64 p2 n3
    ok1 && ok2 && ok3
  else
    false

/-! ### L06: Byte-Stride Monotonicity & `ggml_nbytes` / `rpc_tensor_nbytes` Overflow Guard (`gguf.cpp` L745-757, `ggml-rpc.cpp` L1517-1541) -/

structure TensorStrideInput where
  ne0 : Nat
  ne1 : Nat
  ne2 : Nat
  ne3 : Nat
  blckSize : Nat
  typeSize : Nat
  sizeMax : Nat
  deriving DecidableEq, Repr

/-- Mirrors `gguf.cpp` L736-757 contiguous byte-stride construction with per-stage overflow guards. -/
def tensorStrideBytesAccept (inp : TensorStrideInput) : Bool :=
  if decide (0 < inp.blckSize) &&
     decide (0 < inp.typeSize) &&
     decide (inp.blckSize ≤ inp.ne0) &&
     decide (inp.ne0 % inp.blckSize = 0) &&
     decide (1 ≤ inp.ne1) &&
     decide (1 ≤ inp.ne2) &&
     decide (1 ≤ inp.ne3) then
    let b0 := inp.ne0 / inp.blckSize
    let ok1 := decide (b0 ≤ inp.sizeMax / inp.typeSize)
    let nb1 := inp.typeSize * b0
    let ok2 := decide (nb1 ≤ inp.sizeMax / inp.ne1)
    let nb2 := nb1 * inp.ne1
    let ok3 := decide (nb2 ≤ inp.sizeMax / inp.ne2)
    let nb3 := nb2 * inp.ne2
    let ok4 := decide (nb3 ≤ inp.sizeMax / inp.ne3)
    ok1 && ok2 && ok3 && ok4
  else
    false

/-- Contiguous stride tuple `(nb0, nb1, nb2, nb3, nbytes)` computed identically to `gguf.cpp` L753-757. -/
def computeContiguousStrides (inp : TensorStrideInput) : Nat × Nat × Nat × Nat × Nat :=
  let nb0 := inp.typeSize
  let nb1 := nb0 * (inp.ne0 / inp.blckSize)
  let nb2 := nb1 * inp.ne1
  let nb3 := nb2 * inp.ne2
  let nbytes := nb3 * inp.ne3
  (nb0, nb1, nb2, nb3, nbytes)

/-- Mirrors `rpc_tensor_nbytes` (`ggml-rpc.cpp` L1517-1541) wire-value overflow check. -/
def rpcTensorNbytesAccept (ne0 ne1 ne2 ne3 nb0 nb1 nb2 nb3 blckSz typeSz sizeMax : Nat) : Bool :=
  if ne0 = 0 || ne1 = 0 || ne2 = 0 || ne3 = 0 then
    true
  else if blckSz = 0 then
    false
  else
    let base := if blckSz = 1 then typeSz + (ne0 - 1) * nb0 else (ne0 * nb0) / blckSz
    let t1 := (ne1 - 1) * nb1
    let t2 := (ne2 - 1) * nb2
    let t3 := (ne3 - 1) * nb3
    let ok0 := decide (base ≤ sizeMax)
    let ok1 := decide (t1 ≤ sizeMax - base)
    let s1 := base + t1
    let ok2 := decide (t2 ≤ sizeMax - s1)
    let s2 := s1 + t2
    let ok3 := decide (t3 ≤ sizeMax - s2)
    ok0 && ok1 && ok2 && ok3

/-! ### L07: Quantization Block-Size Non-Zero Divisibility & Row Byte Bound (`gguf.cpp` L725-750, `ggml-rpc.cpp` L1982-1994) -/

/-- Representative real `ggml_type` traits from `ggml/src/ggml.c` (`(blck_size, type_size)`).
    Removed legacy types (`4 = Q4_2`, `5 = Q4_3`, `31..33`, `36..38`) return `(0, 0)`. -/
def ggmlTypeTraits (typeId : Nat) : Nat × Nat :=
  match typeId with
  | 0  => (1, 4)      -- GGML_TYPE_F32
  | 1  => (1, 2)      -- GGML_TYPE_F16
  | 2  => (32, 18)    -- GGML_TYPE_Q4_0
  | 3  => (32, 20)    -- GGML_TYPE_Q4_1
  | 4  => (0, 0)      -- removed GGML_TYPE_Q4_2
  | 5  => (0, 0)      -- removed GGML_TYPE_Q4_3
  | 6  => (32, 22)    -- GGML_TYPE_Q5_0
  | 7  => (32, 24)    -- GGML_TYPE_Q5_1
  | 8  => (32, 34)    -- GGML_TYPE_Q8_0
  | 9  => (32, 36)    -- GGML_TYPE_Q8_1
  | 10 => (256, 84)   -- GGML_TYPE_Q2_K
  | 11 => (256, 110)  -- GGML_TYPE_Q3_K
  | 12 => (256, 144)  -- GGML_TYPE_Q4_K
  | 13 => (256, 176)  -- GGML_TYPE_Q5_K
  | 14 => (256, 210)  -- GGML_TYPE_Q6_K
  | 15 => (256, 292)  -- GGML_TYPE_Q8_K
  | 24 => (1, 1)      -- GGML_TYPE_I8
  | 25 => (1, 2)      -- GGML_TYPE_I16
  | 26 => (1, 4)      -- GGML_TYPE_I32
  | 27 => (1, 8)      -- GGML_TYPE_I64
  | 28 => (1, 8)      -- GGML_TYPE_F64
  | 30 => (1, 2)      -- GGML_TYPE_BF16
  | _  => (0, 0)

structure QuantBlockInput where
  typeId : Nat
  ne0 : Nat
  blckSize : Nat
  typeSize : Nat
  maxRowBytes : Nat
  deriving DecidableEq, Repr

/-- Mirrors `gguf.cpp` L725-750 & `ggml-rpc.cpp` L1982-1994 type-range, non-zero `blck_size`,
    exact row divisibility `ne[0] % blck_size == 0`, and row byte-size representability. -/
def quantBlockAccept (inp : QuantBlockInput) : Bool :=
  decide (inp.typeId < ggmlTypeCount) &&
  decide (0 < inp.blckSize) &&
  decide (0 < inp.typeSize) &&
  decide (inp.ne0 % inp.blckSize = 0) &&
  decide (inp.ne0 / inp.blckSize ≤ inp.maxRowBytes / inp.typeSize)

end LlamaCppCodeCert.Spec.Tensor
