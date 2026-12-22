/-
  LlamaCppCodeCert.Proofs.TensorAbstractEqSat — Pillar 7 (`ConstellationCore.AbstractEqSat`) Soundness Proofs
  Covers L04 (GGUF Alignment & GGML_PAD), L05 (GGML 4D Shape Overflow), L06 (Stride Monotonicity & nbytes),
  L07 (Quantization Block Divisibility), L10 (RPC Graph DAG), L12 (Model Loader Mmap Alignment & Sub-Range),
  and the Master 12-Invariant Composition Theorem.
  Pure Init-only Lean 4.37.0 · Axiom ceiling: strictly <= {propext} (0 Classical.choice, 0 Quot.sound, 0 sorryAx).
-/
import Vendor.ConstellationCoreSingle
import LlamaCppCodeCert.Spec.SecuritySpec
import LlamaCppCodeCert.Spec.GgufModel
import LlamaCppCodeCert.Spec.TensorModel
import LlamaCppCodeCert.Spec.RpcLoaderModel
import LlamaCppCodeCert.Proofs.GgufByteSec

namespace LlamaCppCodeCert.Proofs

open ConstellationCore.ByteSec
open ConstellationCore.AbstractEqSat
open LlamaCppCodeCert.Spec
open LlamaCppCodeCert.Spec.Gguf
open LlamaCppCodeCert.Spec.Tensor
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

private theorem bool_or_cases {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a with
  | true => exact Or.inl rfl
  | false => exact Or.inr h

private theorem bool_eq_false_of_not_true {b : Bool} (h : b = true → False) : b = false := by
  cases b with
  | false => rfl
  | true => exact False.elim (h rfl)

private theorem nat_mul_le_of_le_div {a b m : Nat} (h : a ≤ m / b) : a * b ≤ m :=
  Nat.le_trans (Nat.mul_le_mul_right b h) (Nat.div_mul_le_self m b)

private theorem nat_mul_step_bound {cur dim bound : Nat}
    (hcur : cur ≤ bound) (hstep : mulStepFitsInt64 cur dim = true)
    (hbound : bound = int64MaxNat) : cur * dim ≤ bound := by
  subst hbound
  unfold mulStepFitsInt64 at hstep
  split at hstep
  · exact nat_mul_le_of_le_div (of_decide_eq_true hstep)
  · rename_i hnot
    have hle1 : dim ≤ 1 := Nat.not_lt.mp hnot
    cases dim with
    | zero =>
      rw [Nat.mul_zero]
      exact Nat.zero_le int64MaxNat
    | succ d =>
      cases d with
      | zero =>
        rw [Nat.mul_one]
        exact hcur
      | succ d' =>
        exact False.elim (Nat.not_le.mpr (Nat.succ_lt_succ (Nat.zero_lt_succ d')) hle1)

private theorem int_toNat_eq_of_nonneg {z : Int} (h : (0 : Int) ≤ z) : (z.toNat : Int) = z := by
  cases z with
  | ofNat n => rfl
  | negSucc n => exact False.elim (Int.not_lt.mpr h (Int.negSucc_lt_zero n))

private theorem nat_le_of_int_le {a b : Nat} (h : (a : Int) ≤ (b : Int)) : a ≤ b :=
  Int.ofNat_le.mp h

private theorem nat_mul_le_self_of_pos_factor {a b : Nat} (hb : 1 ≤ b) : a ≤ a * b := by
  have ha_nn : (0 : Int) ≤ (a : Int) := Int.natCast_nonneg a
  have hb_int : (1 : Int) ≤ (b : Int) := Int.ofNat_le.mpr hb
  have hmul : (a : Int) * 1 ≤ (a : Int) * (b : Int) := mul_nonneg_left ha_nn hb_int
  rw [Int.mul_one, ← Int.natCast_mul] at hmul
  exact nat_le_of_int_le hmul

private theorem isPow2Fuel_sound : ∀ (fuel a : Nat), isPow2Fuel fuel a = true → 0 < a ∧ ∃ k, a = 2 ^ k
  | 0, a, h => by
    have h1 : a = 1 := of_decide_eq_true h
    rw [h1]
    exact ⟨Nat.zero_lt_one, ⟨0, rfl⟩⟩
  | fuel + 1, a, h => by
    unfold isPow2Fuel at h
    split at h
    · rename_i h1
      rw [h1]
      exact ⟨Nat.zero_lt_one, ⟨0, rfl⟩⟩
    · split at h
      · exact Bool.noConfusion h
      · split at h
        · rename_i _ hne0 hmod
          have ih := isPow2Fuel_sound fuel (a / 2) h
          cases ih.2 with
          | intro k hk =>
            have hdiv := Nat.div_add_mod a 2
            rw [hmod, Nat.add_zero, hk] at hdiv
            have hpow : 2 * 2 ^ k = 2 ^ (k + 1) := by
              rw [Nat.pow_succ, Nat.mul_comm]
            exact ⟨Nat.pos_of_ne_zero hne0, ⟨k + 1, hdiv.symm.trans hpow⟩⟩
        · exact Bool.noConfusion h

/-! ### L04: GGUF Power-of-Two Alignment & `GGML_PAD` Wraparound Safety (`AbstractEqSat`) -/

/-- L04-1: `ggufAlignPadAccept` enforces Tier-1 `ggufAlignPadSafe` (`gguf.cpp` L618, L801, L808). -/
theorem l04_ggufAlignPad_sound (inp : GgufAlignPadInput) :
    ggufAlignPadSafe inp.nbytes inp.accSize inp.alignment inp.sizeMax (ggufAlignPadAccept inp) := by
  intro hacc
  unfold ggufAlignPadAccept at hacc
  cases hpow : isPow2Nat inp.alignment with
  | false =>
    rw [hpow] at hacc
    exact Bool.noConfusion hacc
  | true =>
    rw [hpow] at hacc
    have hPowProof := isPow2Fuel_sound 64 inp.alignment hpow
    have hAlignPos : 0 < inp.alignment := hPowProof.1
    have hAlignPow2 : ∃ k, inp.alignment = 2 ^ k := hPowProof.2
    have hPadGuard := bool_and_left hacc
    have hAccGuard := bool_and_right hacc
    have hA1Le : inp.alignment - 1 ≤ inp.sizeMax := of_decide_eq_true (bool_and_left hPadGuard)
    have hNLe : inp.nbytes ≤ inp.sizeMax - (inp.alignment - 1) := of_decide_eq_true (bool_and_right hPadGuard)
    have hNoPadWrap : inp.nbytes + (inp.alignment - 1) ≤ inp.sizeMax := by
      have h1 := Nat.add_le_add_right hNLe (inp.alignment - 1)
      rw [Nat.sub_add_cancel hA1Le] at h1
      exact h1
    have hAccLe : inp.accSize ≤ inp.sizeMax := of_decide_eq_true (bool_and_left hAccGuard)
    have hPaddedLe : ((inp.nbytes + inp.alignment - 1) / inp.alignment) * inp.alignment ≤ inp.sizeMax - inp.accSize :=
      of_decide_eq_true (bool_and_right hAccGuard)
    have hNoAccWrap : inp.accSize + ((inp.nbytes + inp.alignment - 1) / inp.alignment) * inp.alignment ≤ inp.sizeMax := by
      have h1 := Nat.add_le_add_left hPaddedLe inp.accSize
      rw [Nat.add_sub_of_le hAccLe] at h1
      exact h1
    exact ⟨hAlignPos, hAlignPow2, hNoPadWrap, hNoAccWrap⟩

/-- L04-2: For every positive alignment, `ggmlPad nbytes align` is `>= nbytes` and divisible by `align`. -/
theorem l04_ggmlPad_ge_self_and_aligned (nbytes align : Nat) (hpos : 0 < align) :
    nbytes ≤ ggmlPad nbytes align ∧ ggmlPad nbytes align % align = 0 := by
  have hne : align ≠ 0 := Nat.ne_of_gt hpos
  unfold ggmlPad
  have hpadEq : (if align = 0 then nbytes else ((nbytes + align - 1) / align) * align) =
      ((nbytes + align - 1) / align) * align := by
    split
    · exact False.elim (hne ‹_›)
    · rfl
  rw [hpadEq]
  have hge : nbytes ≤ ((nbytes + align - 1) / align) * align := by
    have hmodlt : (nbytes + align - 1) % align < align := Nat.mod_lt _ hpos
    have hmodle : (nbytes + align - 1) % align ≤ align - 1 := Nat.le_sub_one_of_lt hmodlt
    have h1 : nbytes + (align - 1) =
        align * ((nbytes + align - 1) / align) + (nbytes + align - 1) % align :=
      Eq.trans (Nat.add_sub_assoc hpos nbytes).symm
        (Nat.div_add_mod (nbytes + align - 1) align).symm
    have h2 : nbytes + (align - 1) ≤ align * ((nbytes + align - 1) / align) + (align - 1) := by
      rw [h1]
      exact Nat.add_le_add_left hmodle _
    have h3 : nbytes ≤ align * ((nbytes + align - 1) / align) := Nat.le_of_add_le_add_right h2
    rw [Nat.mul_comm]
    exact h3
  exact ⟨hge, Nat.mul_mod_left ((nbytes + align - 1) / align) align⟩

/-- L04-3: Pillar 7 `AbstractEqSat` `Sign` + `checkLeChain_sound` certificate proving alignment
    is strictly positive and accumulated padded size is non-negative via e-graph preorder chain. -/
theorem l04_alignPad_abstract_sign_chain (inp : GgufAlignPadInput)
    (hacc : ggufAlignPadAccept inp = true) :
    (0 : Int) < (inp.alignment : Int) ∧
    (0 : Int) ≤ (inp.accSize : Int) + (ggmlPad inp.nbytes inp.alignment : Int) := by
  have hsafe := l04_ggufAlignPad_sound inp hacc
  let ctx : Nat → Sign := fun i =>
    match i with
    | 0 => .pos
    | 1 => .nonNeg
    | 2 => .nonNeg
    | _ => .unknown
  let env : Nat → Int := fun i =>
    match i with
    | 0 => (inp.alignment : Int)
    | 1 => (inp.accSize : Int)
    | 2 => (ggmlPad inp.nbytes inp.alignment : Int)
    | _ => 0
  have hctx : CtxSound ctx env := by
    intro i
    cases i with
    | zero => exact Int.ofNat_lt.mpr hsafe.1
    | succ i1 =>
      cases i1 with
      | zero => exact Int.natCast_nonneg inp.accSize
      | succ i2 =>
        cases i2 with
        | zero => exact Int.natCast_nonneg (ggmlPad inp.nbytes inp.alignment)
        | succ _ => exact True.intro
  have hPos : (0 : Int) < evalTerm env (.var 0) :=
    evalSign_pos_imp_pos hctx (by rfl : evalSign ctx (.var 0) = .pos)
  let tStart : ATerm := .add (.num 0) (.num 0)
  let tMid : ATerm := .add (.var 1) (.num 0)
  let tEnd : ATerm := .add (.var 1) (.var 2)
  have hChain : checkLeChain ctx tStart [tMid, tEnd] = true := rfl
  have hLe : evalTerm env tStart ≤ evalTerm env tEnd :=
    checkLeChain_sound ctx env hctx [tMid, tEnd] tStart hChain
  exact ⟨hPos, hLe⟩

/-! ### L05: GGML 4D Tensor Dimension Product Overflow Safety (`AbstractEqSat`) -/

/-- L05-1: `tensorShapeAccept` enforces Tier-1 `tensorShapeSafe` (`gguf.cpp` L670-709, `ggml.c` L1852-1858). -/
theorem l05_tensorShape_sound (inp : TensorShapeInput) :
    tensorShapeSafe inp.nDims inp.ne0 inp.ne1 inp.ne2 inp.ne3 (tensorShapeAccept inp) := by
  intro hacc
  unfold tensorShapeAccept at hacc
  cases hPre : (decide (1 ≤ inp.nDims ∧ inp.nDims ≤ ggmlMaxDims) &&
                decide (0 ≤ inp.ne0 ∧ inp.ne0 ≤ int64Max) &&
                decide (0 ≤ inp.ne1 ∧ inp.ne1 ≤ int64Max) &&
                decide (0 ≤ inp.ne2 ∧ inp.ne2 ≤ int64Max) &&
                decide (0 ≤ inp.ne3 ∧ inp.ne3 ≤ int64Max)) with
  | false =>
    rw [hPre] at hacc
    exact Bool.noConfusion hacc
  | true =>
    rw [hPre] at hacc
    have hP3 := bool_and_left hPre
    have hNe3 := of_decide_eq_true (bool_and_right hPre)
    have hP2 := bool_and_left hP3
    have hNe2 := of_decide_eq_true (bool_and_right hP3)
    have hP1 := bool_and_left hP2
    have hNe1 := of_decide_eq_true (bool_and_right hP2)
    have hDims := of_decide_eq_true (bool_and_left hP1)
    have hNe0 := of_decide_eq_true (bool_and_right hP1)
    have hOk12 := bool_and_left hacc
    have hOk3 := bool_and_right hacc
    have hOk1 := bool_and_left hOk12
    have hOk2 := bool_and_right hOk12
    have h0Nat : inp.ne0.toNat ≤ int64MaxNat := by
      have hcast : (inp.ne0.toNat : Int) ≤ (int64MaxNat : Int) := by
        rw [int_toNat_eq_of_nonneg hNe0.1]
        exact hNe0.2
      exact nat_le_of_int_le hcast
    have h1Nat : inp.ne0.toNat * inp.ne1.toNat ≤ int64MaxNat :=
      nat_mul_step_bound h0Nat hOk1 rfl
    have h2Nat : inp.ne0.toNat * inp.ne1.toNat * inp.ne2.toNat ≤ int64MaxNat :=
      nat_mul_step_bound h1Nat hOk2 rfl
    have h3Nat : inp.ne0.toNat * inp.ne1.toNat * inp.ne2.toNat * inp.ne3.toNat ≤ int64MaxNat :=
      nat_mul_step_bound h2Nat hOk3 rfl
    have hProdInt : inp.ne0 * inp.ne1 * inp.ne2 * inp.ne3 ≤ 9223372036854775807 := by
      have hIntLe : ((inp.ne0.toNat * inp.ne1.toNat * inp.ne2.toNat * inp.ne3.toNat : Nat) : Int) ≤
          (int64MaxNat : Int) := Int.ofNat_le.mpr h3Nat
      rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul,
          int_toNat_eq_of_nonneg hNe0.1, int_toNat_eq_of_nonneg hNe1.1,
          int_toNat_eq_of_nonneg hNe2.1, int_toNat_eq_of_nonneg hNe3.1] at hIntLe
      exact hIntLe
    exact ⟨hDims.1, hDims.2, hNe0.1, hNe1.1, hNe2.1, hNe3.1, hProdInt⟩

/-- L05-2: Pillar 7 `AbstractEqSat.evalSign_nonNeg_imp_nonNeg` certifies non-negativity of the
    4D tensor element product `ne[0] * ne[1] * ne[2] * ne[3]` for every accepted tensor shape. -/
theorem l05_tensorShape_abstract_nonneg_product (inp : TensorShapeInput)
    (hacc : tensorShapeAccept inp = true) :
    (0 : Int) ≤ inp.ne0 * inp.ne1 * inp.ne2 * inp.ne3 := by
  have hsafe := l05_tensorShape_sound inp hacc
  let ctx : Nat → Sign := fun i =>
    match i with
    | 0 => .nonNeg
    | 1 => .nonNeg
    | 2 => .nonNeg
    | 3 => .nonNeg
    | _ => .unknown
  let env : Nat → Int := fun i =>
    match i with
    | 0 => inp.ne0
    | 1 => inp.ne1
    | 2 => inp.ne2
    | 3 => inp.ne3
    | _ => 0
  have hctx : CtxSound ctx env := by
    intro i
    cases i with
    | zero => exact hsafe.2.2.1
    | succ i1 =>
      cases i1 with
      | zero => exact hsafe.2.2.2.1
      | succ i2 =>
        cases i2 with
        | zero => exact hsafe.2.2.2.2.1
        | succ i3 =>
          cases i3 with
          | zero => exact hsafe.2.2.2.2.2.1
          | succ _ => exact True.intro
  let term : ATerm := .mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3)
  exact evalSign_nonNeg_imp_nonNeg hctx (by rfl : (evalSign ctx term).isNonNeg = true)

/-- L05-3: Pillar 7 `AbstractEqSat.evalSign_pos_imp_pos` certifies strict positivity of the 4D
    element count whenever all four dimensions are strictly positive. -/
theorem l05_tensorShape_positive_dims_strict_pos (ne0 ne1 ne2 ne3 : Int)
    (h0 : (0 : Int) < ne0) (h1 : (0 : Int) < ne1) (h2 : (0 : Int) < ne2) (h3 : (0 : Int) < ne3) :
    (0 : Int) < ne0 * ne1 * ne2 * ne3 := by
  let ctx : Nat → Sign := fun i =>
    match i with
    | 0 => .pos
    | 1 => .pos
    | 2 => .pos
    | 3 => .pos
    | _ => .unknown
  let env : Nat → Int := fun i =>
    match i with
    | 0 => ne0
    | 1 => ne1
    | 2 => ne2
    | 3 => ne3
    | _ => 0
  have hctx : CtxSound ctx env := by
    intro i
    cases i with
    | zero => exact h0
    | succ i1 =>
      cases i1 with
      | zero => exact h1
      | succ i2 =>
        cases i2 with
        | zero => exact h2
        | succ i3 =>
          cases i3 with
          | zero => exact h3
          | succ _ => exact True.intro
  let term : ATerm := .mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3)
  exact evalSign_pos_imp_pos hctx (by rfl : evalSign ctx term = .pos)

/-- L05-4: Any negative tensor dimension is unconditionally rejected (`gguf.cpp` L683). -/
theorem l05_tensorShape_rejects_negative_dim (inp : TensorShapeInput)
    (hneg : inp.ne0 < 0 ∨ inp.ne1 < 0 ∨ inp.ne2 < 0 ∨ inp.ne3 < 0) :
    tensorShapeAccept inp = false := by
  apply bool_eq_false_of_not_true
  intro hacc
  have hsafe := l05_tensorShape_sound inp hacc
  cases hneg with
  | inl h0 => exact Int.not_lt.mpr hsafe.2.2.1 h0
  | inr hrest =>
    cases hrest with
    | inl h1 => exact Int.not_lt.mpr hsafe.2.2.2.1 h1
    | inr hrest2 =>
      cases hrest2 with
      | inl h2 => exact Int.not_lt.mpr hsafe.2.2.2.2.1 h2
      | inr h3 => exact Int.not_lt.mpr hsafe.2.2.2.2.2.1 h3

/-! ### L06: GGML Byte-Stride Monotonicity & `ggml_nbytes` / `rpc_tensor_nbytes` Safety (`AbstractEqSat`) -/

/-- L06-1: `tensorStrideBytesAccept` enforces Tier-1 `tensorStrideBytesSafe` (`nb[0] ≤ nb[1] ≤ nb[2] ≤ nb[3]`
    and `nb[3] * ne[3] ≤ sizeMax`) using `AbstractEqSat.mul_nonneg_left`. -/
theorem l06_tensorStrideBytes_sound (inp : TensorStrideInput) :
    tensorStrideBytesSafe inp.ne0 inp.ne1 inp.ne2 inp.ne3 inp.blckSize inp.typeSize inp.sizeMax
      (tensorStrideBytesAccept inp) := by
  intro hacc
  unfold tensorStrideBytesAccept at hacc
  cases hPre : (decide (0 < inp.blckSize) &&
                decide (0 < inp.typeSize) &&
                decide (inp.blckSize ≤ inp.ne0) &&
                decide (inp.ne0 % inp.blckSize = 0) &&
                decide (1 ≤ inp.ne1) &&
                decide (1 ≤ inp.ne2) &&
                decide (1 ≤ inp.ne3)) with
  | false =>
    rw [hPre] at hacc
    exact Bool.noConfusion hacc
  | true =>
    rw [hPre] at hacc
    have hP6 := bool_and_left hPre
    have hNe3Ge1 : 1 ≤ inp.ne3 := of_decide_eq_true (bool_and_right hPre)
    have hP5 := bool_and_left hP6
    have hNe2Ge1 : 1 ≤ inp.ne2 := of_decide_eq_true (bool_and_right hP6)
    have hP4 := bool_and_left hP5
    have hNe1Ge1 : 1 ≤ inp.ne1 := of_decide_eq_true (bool_and_right hP5)
    have hP3 := bool_and_left hP4
    have hP2 := bool_and_left hP3
    have hBlckLe : inp.blckSize ≤ inp.ne0 := of_decide_eq_true (bool_and_right hP3)
    have hBlckPos : 0 < inp.blckSize := of_decide_eq_true (bool_and_left hP2)
    have hTypePos : 0 < inp.typeSize := of_decide_eq_true (bool_and_right hP2)
    have hB0Ge1 : 1 ≤ inp.ne0 / inp.blckSize := (Nat.le_div_iff_mul_le hBlckPos).mpr (by rw [Nat.one_mul]; exact hBlckLe)
    have hOk4 : inp.typeSize * (inp.ne0 / inp.blckSize) * inp.ne1 * inp.ne2 ≤ inp.sizeMax / inp.ne3 :=
      of_decide_eq_true (bool_and_right hacc)
    exact ⟨hBlckPos, hTypePos,
           nat_mul_le_self_of_pos_factor hB0Ge1,
           nat_mul_le_self_of_pos_factor hNe1Ge1,
           nat_mul_le_self_of_pos_factor hNe2Ge1,
           nat_mul_le_of_le_div hOk4⟩

/-- L06-2: Pillar 7 `AbstractEqSat.checkLeChain_sound` + `evalSign_pos_imp_pos` certify that
    `nb0 ≤ nb1` via a constructive e-graph step and `0 < nb3` via abstract `Sign` evaluation. -/
theorem l06_tensorStride_abstract_pos_chain (inp : TensorStrideInput)
    (hacc : tensorStrideBytesAccept inp = true) :
    let (_, nb1, _, nb3, _) := computeContiguousStrides inp
    (0 : Int) < (nb3 : Int) ∧ (inp.typeSize : Int) ≤ (nb1 : Int) := by
  have hsafe := l06_tensorStrideBytes_sound inp hacc
  have hTypePos : 0 < inp.typeSize := hsafe.2.1
  have hNb0Le1 : inp.typeSize ≤ inp.typeSize * (inp.ne0 / inp.blckSize) := hsafe.2.2.1
  have hNb1Le2 : inp.typeSize * (inp.ne0 / inp.blckSize) ≤ inp.typeSize * (inp.ne0 / inp.blckSize) * inp.ne1 :=
    hsafe.2.2.2.1
  have hNb2Le3 : inp.typeSize * (inp.ne0 / inp.blckSize) * inp.ne1 ≤
      inp.typeSize * (inp.ne0 / inp.blckSize) * inp.ne1 * inp.ne2 := hsafe.2.2.2.2.1
  have hNb3Pos : 0 < inp.typeSize * (inp.ne0 / inp.blckSize) * inp.ne1 * inp.ne2 :=
    Nat.lt_of_lt_of_le hTypePos (Nat.le_trans hNb0Le1 (Nat.le_trans hNb1Le2 hNb2Le3))
  have hB0Pos : 1 ≤ inp.ne0 / inp.blckSize := by
    cases hb : inp.ne0 / inp.blckSize with
    | zero =>
      rw [hb, Nat.mul_zero] at hNb0Le1
      exact False.elim (Nat.not_le.mpr hTypePos hNb0Le1)
    | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
  let b0Rem : Nat := inp.ne0 / inp.blckSize - 1
  let ctx : Nat → Sign := fun i =>
    match i with
    | 0 => .pos
    | 1 => .nonNeg
    | 2 => .pos
    | _ => .unknown
  let env : Nat → Int := fun i =>
    match i with
    | 0 => (inp.typeSize : Int)
    | 1 => (b0Rem : Int)
    | 2 => ((inp.typeSize * (inp.ne0 / inp.blckSize) * inp.ne1 * inp.ne2 : Nat) : Int)
    | _ => 0
  have hctx : CtxSound ctx env := by
    intro i
    cases i with
    | zero => exact Int.ofNat_lt.mpr hTypePos
    | succ i1 =>
      cases i1 with
      | zero => exact Int.natCast_nonneg b0Rem
      | succ i2 =>
        cases i2 with
        | zero => exact Int.ofNat_lt.mpr hNb3Pos
        | succ _ => exact True.intro
  have hPos3 : (0 : Int) < evalTerm env (.var 2) :=
    evalSign_pos_imp_pos hctx (by rfl : evalSign ctx (.var 2) = .pos)
  let tStart : ATerm := .mul (.var 0) (.add (.num 1) (.num 0))
  let tNext : ATerm := .mul (.var 0) (.add (.num 1) (.var 1))
  have hChain : checkLeChain ctx tStart [tNext] = true := rfl
  have hLe : evalTerm env tStart ≤ evalTerm env tNext :=
    checkLeChain_sound ctx env hctx [tNext] tStart hChain
  have hLhsEq : evalTerm env tStart = (inp.typeSize : Int) := by
    show (inp.typeSize : Int) * (1 + 0) = (inp.typeSize : Int)
    rw [Int.add_zero, Int.mul_one]
  have hRhsEq : evalTerm env tNext = ((inp.typeSize * (inp.ne0 / inp.blckSize) : Nat) : Int) := by
    show (inp.typeSize : Int) * (1 + (b0Rem : Int)) = ((inp.typeSize * (inp.ne0 / inp.blckSize) : Nat) : Int)
    have h1b : (1 : Nat) + b0Rem = inp.ne0 / inp.blckSize := by
      rw [Nat.add_comm]
      exact Nat.sub_add_cancel hB0Pos
    rw [← Int.natCast_one, ← Int.natCast_add, h1b, ← Int.natCast_mul]
  rw [hLhsEq, hRhsEq] at hLe
  exact ⟨hPos3, hLe⟩

/-- L06-3: Pillar 7 `AbstractEqSat.mul_pos_strict_left` certifies strict stride growth `nb1 < nb2`
    whenever `1 < ne1`. -/
theorem l06_tensorStride_strict_growth (inp : TensorStrideInput)
    (hacc : tensorStrideBytesAccept inp = true) (hgt1 : 1 < inp.ne1) :
    let (_, nb1, nb2, _, _) := computeContiguousStrides inp
    (nb1 : Int) < (nb2 : Int) := by
  have hsafe := l06_tensorStrideBytes_sound inp hacc
  have hNb1Pos : (0 : Int) < ((inp.typeSize * (inp.ne0 / inp.blckSize) : Nat) : Int) :=
    Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le hsafe.2.1 hsafe.2.2.1)
  have h1Lt : (1 : Int) < (inp.ne1 : Int) := Int.ofNat_lt.mpr hgt1
  have hStrict := mul_pos_strict_left hNb1Pos h1Lt
  rw [Int.mul_one, ← Int.natCast_mul] at hStrict
  exact hStrict

/-- L06-4: `rpcTensorNbytesAccept` (`ggml-rpc.cpp` L1517-1541) guarantees non-overflowing wire
    byte-span accumulation across all 4 dimensions. -/
theorem l06_rpcTensorNbytes_non_overflow (ne0 ne1 ne2 ne3 nb0 nb1 nb2 nb3 blckSz typeSz sizeMax : Nat)
    (hacc : rpcTensorNbytesAccept ne0 ne1 ne2 ne3 nb0 nb1 nb2 nb3 blckSz typeSz sizeMax = true)
    (h0 : 0 < ne0) (h1 : 0 < ne1) (h2 : 0 < ne2) (h3 : 0 < ne3) :
    0 < blckSz ∧
    (if blckSz = 1 then typeSz + (ne0 - 1) * nb0 else (ne0 * nb0) / blckSz) +
      (ne1 - 1) * nb1 + (ne2 - 1) * nb2 + (ne3 - 1) * nb3 ≤ sizeMax := by
  unfold rpcTensorNbytesAccept at hacc
  split at hacc
  · rename_i hzero
    cases bool_or_cases hzero with
    | inl h012 =>
      cases bool_or_cases h012 with
      | inl h01 =>
        cases bool_or_cases h01 with
        | inl he0 => exact False.elim (Nat.ne_of_gt h0 (of_decide_eq_true he0))
        | inr he1 => exact False.elim (Nat.ne_of_gt h1 (of_decide_eq_true he1))
      | inr he2 => exact False.elim (Nat.ne_of_gt h2 (of_decide_eq_true he2))
    | inr he3 => exact False.elim (Nat.ne_of_gt h3 (of_decide_eq_true he3))
  · split at hacc
    · exact Bool.noConfusion hacc
    · rename_i hbne
      let base := if blckSz = 1 then typeSz + (ne0 - 1) * nb0 else (ne0 * nb0) / blckSz
      let t1 := (ne1 - 1) * nb1
      let t2 := (ne2 - 1) * nb2
      let t3 := (ne3 - 1) * nb3
      have hOk012 := bool_and_left hacc
      have hOk3 : t3 ≤ sizeMax - (base + t1 + t2) := of_decide_eq_true (bool_and_right hacc)
      have hOk01 := bool_and_left hOk012
      have hOk2 : t2 ≤ sizeMax - (base + t1) := of_decide_eq_true (bool_and_right hOk012)
      have hOk0 : base ≤ sizeMax := of_decide_eq_true (bool_and_left hOk01)
      have hOk1 : t1 ≤ sizeMax - base := of_decide_eq_true (bool_and_right hOk01)
      have hs1 : base + t1 ≤ sizeMax := by
        have h := Nat.add_le_add_left hOk1 base
        rw [Nat.add_sub_of_le hOk0] at h
        exact h
      have hs2 : base + t1 + t2 ≤ sizeMax := by
        have h := Nat.add_le_add_left hOk2 (base + t1)
        rw [Nat.add_sub_of_le hs1] at h
        exact h
      have hs3 : base + t1 + t2 + t3 ≤ sizeMax := by
        have h := Nat.add_le_add_left hOk3 (base + t1 + t2)
        rw [Nat.add_sub_of_le hs2] at h
        exact h
      exact ⟨Nat.pos_of_ne_zero hbne, hs3⟩

/-! ### L07: Quantization Block-Size Divisibility & Row Byte-Bound Safety (`AbstractEqSat`) -/

/-- L07-1: `quantBlockAccept` enforces Tier-1 `quantBlockSafe` (`gguf.cpp` L725-750, `ggml-rpc.cpp` L1982-1994). -/
theorem l07_quantBlock_sound (inp : QuantBlockInput) :
    quantBlockSafe inp.typeId inp.ne0 inp.blckSize inp.typeSize inp.maxRowBytes
      (quantBlockAccept inp) := by
  intro hacc
  unfold quantBlockAccept at hacc
  have h4 := bool_and_left hacc
  have hRowDiv : inp.ne0 / inp.blckSize ≤ inp.maxRowBytes / inp.typeSize :=
    of_decide_eq_true (bool_and_right hacc)
  have h3 := bool_and_left h4
  have hMod : inp.ne0 % inp.blckSize = 0 := of_decide_eq_true (bool_and_right h4)
  have h2 := bool_and_left h3
  have hTypePos : 0 < inp.typeSize := of_decide_eq_true (bool_and_right h3)
  have hBlckPos : 0 < inp.blckSize := of_decide_eq_true (bool_and_right h2)
  have hTypeLt : inp.typeId < ggmlTypeCount := of_decide_eq_true (bool_and_left h2)
  exact ⟨hTypeLt, hBlckPos, hTypePos, hMod, nat_mul_le_of_le_div hRowDiv⟩

/-- L07-2: Exact quantization block tiling: `(ne0 / blckSize) * blckSize = ne0` with zero remainder. -/
theorem l07_quantBlock_exact_block_reconstruct (inp : QuantBlockInput)
    (hacc : quantBlockAccept inp = true) :
    (inp.ne0 / inp.blckSize) * inp.blckSize = inp.ne0 := by
  have hsafe := l07_quantBlock_sound inp hacc
  have hdiv := Nat.div_add_mod inp.ne0 inp.blckSize
  rw [hsafe.2.2.2.1, Nat.add_zero, Nat.mul_comm] at hdiv
  exact hdiv

/-- L07-3: Pillar 7 `AbstractEqSat.evalSign_pos_imp_pos` + `mul_nonneg_left` certify strict positivity
    of `blckSize * typeSize` and monotonic row byte scaling across block counts. -/
theorem l07_quantBlock_abstract_sign_and_row_mono (inp : QuantBlockInput)
    (hacc : quantBlockAccept inp = true) (b1 b2 : Nat) (hble : b1 ≤ b2) :
    (0 : Int) < (inp.blckSize : Int) * (inp.typeSize : Int) ∧
    (inp.typeSize : Int) * (b1 : Int) ≤ (inp.typeSize : Int) * (b2 : Int) := by
  have hsafe := l07_quantBlock_sound inp hacc
  let ctx : Nat → Sign := fun i =>
    match i with
    | 0 => .pos
    | 1 => .pos
    | _ => .unknown
  let env : Nat → Int := fun i =>
    match i with
    | 0 => (inp.blckSize : Int)
    | 1 => (inp.typeSize : Int)
    | _ => 0
  have hctx : CtxSound ctx env := by
    intro i
    cases i with
    | zero => exact Int.ofNat_lt.mpr hsafe.2.1
    | succ i1 =>
      cases i1 with
      | zero => exact Int.ofNat_lt.mpr hsafe.2.2.1
      | succ _ => exact True.intro
  have hProdPos : (0 : Int) < evalTerm env (.mul (.var 0) (.var 1)) :=
    evalSign_pos_imp_pos hctx (by rfl : evalSign ctx (.mul (.var 0) (.var 1)) = .pos)
  have hTszNn : (0 : Int) ≤ (inp.typeSize : Int) := Int.natCast_nonneg inp.typeSize
  exact ⟨hProdPos, mul_nonneg_left hTszNn (Int.ofNat_le.mpr hble)⟩

/-- L07-4: Removed legacy types (`blckSize = 0`) or unaligned rows (`ne0 % blckSize ≠ 0`) are rejected. -/
theorem l07_quantBlock_rejects_zero_block_or_unaligned (inp : QuantBlockInput)
    (hbad : inp.blckSize = 0 ∨ inp.ne0 % inp.blckSize ≠ 0) :
    quantBlockAccept inp = false := by
  apply bool_eq_false_of_not_true
  intro hacc
  have hsafe := l07_quantBlock_sound inp hacc
  cases hbad with
  | inl hz =>
    rw [hz] at hsafe
    exact Nat.lt_irrefl 0 hsafe.2.1
  | inr hne => exact hne hsafe.2.2.2.1

/-! ### L10: GGML-RPC Graph Deserialization DAG, Op Bounds & Null-Deref Safety (`AbstractEqSat`) -/

/-- L10-1: `rpcGraphDagAccept` enforces Tier-1 `rpcGraphDagSafe` (`ggml-rpc.cpp` L1587-1616, L1781-1797). -/
theorem l10_rpcGraphDag_sound (inp : RpcGraphNodeInput) :
    rpcGraphDagSafe inp.id inp.opId inp.curIdx inp.nTensors inp.srcIdx
      (rpcOpHasClientPtrs inp.opId) inp.hasBuf inp.hasData inp.hasSrc
      (rpcGraphDagAccept inp) := by
  intro hacc
  unfold rpcGraphDagAccept at hacc
  have h6 := bool_and_left hacc
  have hSrcOk := bool_and_right hacc
  have h5 := bool_and_left h6
  have hCurLt : inp.curIdx < inp.nTensors := of_decide_eq_true (bool_and_right h6)
  have h4 := bool_and_left h5
  have hDataGuard := bool_and_right h5
  have h3 := bool_and_left h4
  have hNoCli := bool_and_right h4
  have h2 := bool_and_left h3
  have hOpLt : inp.opId < ggmlOpCount := of_decide_eq_true (bool_and_right h3)
  have hIdPos : 0 < inp.id := of_decide_eq_true (bool_and_left h2)
  have hCliFalse : rpcOpHasClientPtrs inp.opId = false := by
    cases hc : rpcOpHasClientPtrs inp.opId with
    | false => rfl
    | true =>
      rw [hc] at hNoCli
      exact Bool.noConfusion hNoCli
  have hBufOfData : inp.hasData = true → inp.hasBuf = true := by
    intro hd
    rw [hd] at hDataGuard
    cases hb : inp.hasBuf with
    | true => rfl
    | false =>
      rw [hb] at hDataGuard
      exact Bool.noConfusion hDataGuard
  refine ⟨hIdPos, hOpLt, hCliFalse, hBufOfData, hCurLt, ?_⟩
  intro hs
  rw [hs] at hSrcOk
  exact of_decide_eq_true hSrcOk

/-- L10-2: Pillar 7 `AbstractEqSat.evalSign_pos_imp_pos` certifies strictly positive topological
    index gaps `curIdx - srcIdx > 0` and `nTensors - curIdx > 0` (DAG acyclicity & table bounds). -/
theorem l10_rpcGraphDag_abstract_topo_gaps_pos (inp : RpcGraphNodeInput)
    (hacc : rpcGraphDagAccept inp = true) (hsrc : inp.hasSrc = true) :
    (0 : Int) < (inp.id : Int) ∧
    (0 : Int) < ((inp.curIdx - inp.srcIdx : Nat) : Int) * ((inp.nTensors - inp.curIdx : Nat) : Int) := by
  have hsafe := l10_rpcGraphDag_sound inp hacc
  have hGap1 : 0 < inp.curIdx - inp.srcIdx := Nat.sub_pos_of_lt (hsafe.2.2.2.2.2 hsrc)
  have hGap2 : 0 < inp.nTensors - inp.curIdx := Nat.sub_pos_of_lt hsafe.2.2.2.2.1
  let ctx : Nat → Sign := fun i =>
    match i with
    | 0 => .pos
    | 1 => .pos
    | 2 => .pos
    | _ => .unknown
  let env : Nat → Int := fun i =>
    match i with
    | 0 => (inp.id : Int)
    | 1 => ((inp.curIdx - inp.srcIdx : Nat) : Int)
    | 2 => ((inp.nTensors - inp.curIdx : Nat) : Int)
    | _ => 0
  have hctx : CtxSound ctx env := by
    intro i
    cases i with
    | zero => exact Int.ofNat_lt.mpr hsafe.1
    | succ i1 =>
      cases i1 with
      | zero => exact Int.ofNat_lt.mpr hGap1
      | succ i2 =>
        cases i2 with
        | zero => exact Int.ofNat_lt.mpr hGap2
        | succ _ => exact True.intro
  exact ⟨evalSign_pos_imp_pos hctx (by rfl : evalSign ctx (.var 0) = .pos),
         evalSign_pos_imp_pos hctx (by rfl : evalSign ctx (.mul (.var 1) (.var 2)) = .pos)⟩

/-- L10-3: Any RPC op carrying client function pointers (`GGML_OP_MAP_CUSTOM1..3`, `GGML_OP_CUSTOM`)
    is rejected (`ggml-rpc.cpp` L1587-1602). -/
theorem l10_rpcGraphDag_rejects_custom_client_ptrs (inp : RpcGraphNodeInput)
    (hcli : rpcOpHasClientPtrs inp.opId = true) :
    rpcGraphDagAccept inp = false := by
  apply bool_eq_false_of_not_true
  intro hacc
  have hsafe := l10_rpcGraphDag_sound inp hacc
  rw [hcli] at hsafe
  exact Bool.noConfusion hsafe.2.2.1

/-! ### L12: Model Loader Mmap Alignment, Span Containment & Lazy Sub-Range Safety (`ByteSec` + `AbstractEqSat`) -/

/-- L12-1: `mmapSpanAlignAccept` enforces Tier-1 `mmapSpanAlignSafe` (`llama-model-loader.h` L44-47,
    `llama-model-loader.cpp` L782-786, L1719, L1899). -/
theorem l12_mmapSpanAlign_sound (inp : MmapSpanAlignInput) :
    mmapSpanAlignSafe inp.dataOff inp.tensorOff inp.tensorBytes inp.rangeOff inp.rangeSize
      inp.mmapSize inp.fileSize inp.tensorAlign inp.useMmap (mmapSpanAlignAccept inp) := by
  intro hacc
  unfold mmapSpanAlignAccept at hacc
  have h3 := bool_and_left hacc
  have hSubWin := (sliceInBounds_iff inp.rangeOff inp.rangeSize inp.tensorBytes).mp (bool_and_right hacc)
  have h2 := bool_and_left h3
  have hWeightWin := (sliceInBounds_iff (inp.dataOff + inp.tensorOff) inp.tensorBytes inp.mmapSize).mp
    (bool_and_right h3)
  have hAlignOk := bool_and_left h2
  have hMapLe : inp.mmapSize ≤ inp.fileSize := of_decide_eq_true (bool_and_right h2)
  refine ⟨?_, hWeightWin.2.2, hMapLe, hSubWin.2.2⟩
  intro hmmap
  rw [hmmap] at hAlignOk
  exact ⟨of_decide_eq_true (bool_and_left hAlignOk), of_decide_eq_true (bool_and_right hAlignOk)⟩

/-- L12-2: Composes Pillar 6 `ByteSec.subwindow_safe` with Pillar 7 `AbstractEqSat.checkLeChain_sound`
    to prove every lazy sub-range read stays strictly within `[0, fileSize)` and non-negative. -/
theorem l12_mmapSpan_subrange_transitive_safe (inp : MmapSpanAlignInput)
    (hacc : mmapSpanAlignAccept inp = true) :
    sliceInBounds (inp.dataOff + inp.tensorOff + inp.rangeOff) inp.rangeSize inp.fileSize = true ∧
    ((inp.dataOff + inp.tensorOff : Nat) : Int) ≤
      ((inp.dataOff + inp.tensorOff : Nat) : Int) + ((inp.rangeOff : Int) + (inp.rangeSize : Int)) := by
  have hsafe := l12_mmapSpanAlign_sound inp hacc
  unfold mmapSpanAlignAccept at hacc
  have hSubWin : sliceInBounds inp.rangeOff inp.rangeSize inp.tensorBytes = true := bool_and_right hacc
  have hWeightFile : sliceInBounds (inp.dataOff + inp.tensorOff) inp.tensorBytes inp.fileSize = true :=
    (sliceInBounds_iff (inp.dataOff + inp.tensorOff) inp.tensorBytes inp.fileSize).mpr
      ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hsafe.2.1 hsafe.2.2.1),
       Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans hsafe.2.1 hsafe.2.2.1),
       Nat.le_trans hsafe.2.1 hsafe.2.2.1⟩
  have hRangeFile := subwindow_safe (inp.dataOff + inp.tensorOff) inp.tensorBytes inp.fileSize
    inp.rangeOff inp.rangeSize hWeightFile hSubWin
  let ctx : Nat → Sign := fun i =>
    match i with
    | 0 => .nonNeg
    | 1 => .nonNeg
    | 2 => .nonNeg
    | _ => .unknown
  let env : Nat → Int := fun i =>
    match i with
    | 0 => ((inp.dataOff + inp.tensorOff : Nat) : Int)
    | 1 => (inp.rangeOff : Int)
    | 2 => (inp.rangeSize : Int)
    | _ => 0
  have hctx : CtxSound ctx env := by
    intro i
    cases i with
    | zero => exact Int.natCast_nonneg (inp.dataOff + inp.tensorOff)
    | succ i1 =>
      cases i1 with
      | zero => exact Int.natCast_nonneg inp.rangeOff
      | succ i2 =>
        cases i2 with
        | zero => exact Int.natCast_nonneg inp.rangeSize
        | succ _ => exact True.intro
  let tStart : ATerm := .add (.var 0) (.add (.num 0) (.num 0))
  let tMid : ATerm := .add (.var 0) (.add (.var 1) (.num 0))
  let tEnd : ATerm := .add (.var 0) (.add (.var 1) (.var 2))
  have hChain : checkLeChain ctx tStart [tMid, tEnd] = true := rfl
  have hLe : evalTerm env tStart ≤ evalTerm env tEnd :=
    checkLeChain_sound ctx env hctx [tMid, tEnd] tStart hChain
  have hStartEq : evalTerm env tStart = ((inp.dataOff + inp.tensorOff : Nat) : Int) := by
    show ((inp.dataOff + inp.tensorOff : Nat) : Int) + (0 + 0) = ((inp.dataOff + inp.tensorOff : Nat) : Int)
    rw [Int.add_zero, Int.add_zero]
  rw [hStartEq] at hLe
  exact ⟨hRangeFile, hLe⟩

/-! ### Master End-to-End 12-Invariant Soundness Composition (L01–L12) -/

/-- Master certificate composing all 12 Tier-1 security predicates (`L01–L12`) simultaneously
    under Pillars 6 (`ByteSec`) and 7 (`AbstractEqSat`). -/
theorem master_l01_through_l12_all_safe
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
  ⟨l01_ggufHeader_sound i1, l02_ggufStr_sound i2, l03_ggufArray_sound i3, l04_ggufAlignPad_sound i4,
   l05_tensorShape_sound i5, l06_tensorStrideBytes_sound i6, l07_quantBlock_sound i7, l08_tensorSpan_sound i8,
   l09_rpcFrameRegion_sound i9, l10_rpcGraphDag_sound i10, l11_vocabBounds_sound i11, l12_mmapSpanAlign_sound i12⟩

end LlamaCppCodeCert.Proofs
