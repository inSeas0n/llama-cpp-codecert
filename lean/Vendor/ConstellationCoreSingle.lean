/-
  ConstellationCoreSingle.lean — Deterministic Zero-Network Single-File Amalgamation
  Version: 1.2.0 · Lean Toolchain: leanprover/lean4:v4.37.0 (Pure-Init, 0 Mathlib)
  Axiom Ceiling: strictly <= {propext, Quot.sound} (ZERO Classical.choice, ZERO sorryAx)
  Author: Jordan D. Endres (Independent Researcher, Madison, WI; ORCID 0009-0007-1081-324X)
  License: MIT
  sources_manifest_sha256: d98c7a5663c8c9389b2cc849a654ef7e4ef3b017af9037ca1d2f913de08c6800
  source_sha256[lean/ConstellationCore/RatQ.lean]: 46d59ffe9d495e1af21f4cf90ce5a5a73b151626b59bdb14b413a33eaa5b795b
  source_sha256[lean/ConstellationCore/LinAlg.lean]: 1d812649403145a43fb50382ac3b50e34a2cb134c7c35d78107b331fa9d75b87
  source_sha256[lean/ConstellationCore/CertComb.lean]: 0a6235189dd39d11fb99a6095ec9076205c4eca0c36343d4223491e80fdab61d
  source_sha256[lean/ConstellationCore/Protocol.lean]: 2d7e0f52b7756870c0a2999ee96d8db4a5026ab349b7d9496e350d8a5c1112ab
  source_sha256[lean/ConstellationCore/CryptoPrim.lean]: 7e820efdc25f03c0f32fe8b54868577960e60fa44c9c7a221c7e1ce24c59e756
  source_sha256[lean/ConstellationCore/ByteSec.lean]: 1cd715a9e9df75ee5249dc197a718ef04a2ac45c2fcc46963daa321efc67a5eb
  source_sha256[lean/ConstellationCore/AbstractEqSat.lean]: 1a3c16ac2c596432d1faf7c2cf683b778f5d50b06cf53df3fe1c097e01d5abdd
  Generated deterministically by scripts/build_amalgamation.py — DO NOT EDIT BY HAND.
-/

-- ============================================================================
-- BEGIN AMALGAMATED MODULE: ConstellationCore.RatQ (lean/ConstellationCore/RatQ.lean)
-- sha256: 46d59ffe9d495e1af21f4cf90ce5a5a73b151626b59bdb14b413a33eaa5b795b
-- ============================================================================
/-
  ConstellationCore.RatQ — Pillar 1: Division-Free Ordered Rationals & Int Inequalities
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero sorryAx).
  Axiom ceiling: strictly <= {propext, Quot.sound}.
-/

namespace ConstellationCore

/-- Division-free exact rational `num / den` with constructive positive denominator. -/
structure RatQ where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace RatQ

/-! ### Constructive `Int` Algebra & Order Helpers (Zero `Classical.choice`) -/

theorem int_mul4 (a b c d : Int) : a * b * (c * d) = a * c * (b * d) := by
  rw [Int.mul_assoc, Int.mul_left_comm b c d, ← Int.mul_assoc]

theorem int_mul_mul_mul_comm (a b c d : Int) : a * b * c * d = a * c * b * d := by
  rw [Int.mul_assoc a b c, Int.mul_comm b c, ← Int.mul_assoc a c b]

theorem int_sq_nonneg (x : Int) : (0 : Int) ≤ x * x := by
  cases x with
  | ofNat n =>
    show (0 : Int) ≤ (n : Int) * (n : Int)
    rw [← Int.natCast_mul]
    exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = (((n + 1) * (n + 1) : Nat) : Int) := rfl
    rw [h]
    exact Int.natCast_nonneg ((n + 1) * (n + 1))

theorem int_add_le_add {a b c d : Int} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d :=
  Int.le_trans (Int.add_le_add_right hab c) (Int.add_le_add_left hcd b)

theorem int_mul_nonneg {a b : Int} (ha : (0 : Int) ≤ a) (hb : (0 : Int) ≤ b) :
    (0 : Int) ≤ a * b :=
  Int.mul_nonneg ha hb

theorem int_mul_le_mul_of_nonneg_left {a b c : Int} (h : a ≤ b) (hc : (0 : Int) ≤ c) :
    c * a ≤ c * b :=
  Int.mul_le_mul_of_nonneg_left h hc

theorem int_mul_le_mul_of_nonneg_right {a b c : Int} (h : a ≤ b) (hc : (0 : Int) ≤ c) :
    a * c ≤ b * c :=
  Int.mul_le_mul_of_nonneg_right h hc

theorem int_le_of_mul_le_mul_right {a b c : Int} (h : a * c ≤ b * c) (hc : (0 : Int) < c) :
    a ≤ b :=
  Int.le_of_mul_le_mul_right h hc

theorem int_lt_of_mul_lt_mul_right {a b c : Int} (h : a * c < b * c) (hc : (0 : Int) < c) :
    a < b :=
  Int.lt_of_mul_lt_mul_right h (Int.le_of_lt hc)

theorem int_sub_sq_expand (a b : Int) :
    (a - b) * (a - b) = a * a + b * b - 2 * a * b := by
  have h2 : (2 : Int) * a * b = a * b + a * b := by
    have h11 : (2 : Int) = 1 + 1 := rfl
    rw [h11, Int.add_mul, Int.one_mul, Int.add_mul]
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  rw [Int.neg_add, Int.neg_neg]
  rw [h2, Int.neg_add]
  rw [Int.add_assoc (a * a) (-(a * b)) (-(a * b) + b * b)]
  rw [Int.add_comm (-(a * b)) (b * b)]
  rw [Int.add_left_comm (-(a * b)) (b * b) (-(a * b))]
  rw [← Int.add_assoc (a * a) (b * b) (-(a * b) + -(a * b))]

theorem int_am_gm (a b : Int) : 2 * a * b ≤ a * a + b * b := by
  have hsq : (0 : Int) ≤ (a - b) * (a - b) := int_sq_nonneg (a - b)
  rw [int_sub_sq_expand] at hsq
  exact Int.sub_nonneg.mp hsq

theorem int_toNat_pos_of_pos {z : Int} (h : (0 : Int) < z) : 0 < z.toNat := by
  cases z with
  | ofNat n => exact Int.ofNat_lt.mp h
  | negSucc n =>
    exact False.elim (Int.not_lt.mpr (Int.le_of_lt (Int.negSucc_lt_zero n)) h)

theorem int_mul_pos {a b : Int} (ha : (0 : Int) < a) (hb : (0 : Int) < b) :
    (0 : Int) < a * b :=
  Int.mul_pos ha hb

/-! ### `RatQ` Constructors, Operations & Relations -/

def ofInt (n : Int) : RatQ := ⟨n, 1, Nat.zero_lt_one⟩

def zero : RatQ := ofInt 0

def one : RatQ := ofInt 1

def neg (a : RatQ) : RatQ := ⟨-a.num, a.den, a.den_pos⟩

def add (a b : RatQ) : RatQ :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
    Nat.mul_pos a.den_pos b.den_pos⟩

def sub (a b : RatQ) : RatQ := add a (neg b)

def mul (a b : RatQ) : RatQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def sq (a : RatQ) : RatQ := mul a a

def abs (a : RatQ) : RatQ := ⟨(a.num.natAbs : Int), a.den, a.den_pos⟩

def eqv (a b : RatQ) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)

def le (a b : RatQ) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def lt (a b : RatQ) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

instance instDecidableEqv (a b : RatQ) : Decidable (eqv a b) :=
  Int.decEq (a.num * (b.den : Int)) (b.num * (a.den : Int))

instance instDecidableLe (a b : RatQ) : Decidable (le a b) :=
  Int.decLe (a.num * (b.den : Int)) (b.num * (a.den : Int))

instance instDecidableLt (a b : RatQ) : Decidable (lt a b) :=
  Int.decLt (a.num * (b.den : Int)) (b.num * (a.den : Int))

def beqRat (a b : RatQ) : Bool := decide (eqv a b)

def bleRat (a b : RatQ) : Bool := decide (le a b)

def bltRat (a b : RatQ) : Bool := decide (lt a b)

/-! ### `RatQ` Equivalence, Order & Ring Laws -/

theorem den_int_pos (a : RatQ) : (0 : Int) < (a.den : Int) :=
  Int.ofNat_lt.mpr a.den_pos

theorem den_int_nonneg (a : RatQ) : (0 : Int) ≤ (a.den : Int) :=
  Int.natCast_nonneg a.den

theorem pos_num_of_zero_lt {b : RatQ} (hb : lt zero b) : (0 : Int) < b.num := by
  have h : (0 : Int) * (b.den : Int) < b.num * ((1 : Nat) : Int) := hb
  rw [Int.zero_mul, Int.natCast_one, Int.mul_one] at h
  exact h

/-- Division by a strictly positive rational without any `Classical.choice`. -/
def divPos (a b : RatQ) (hb : lt zero b) : RatQ :=
  ⟨a.num * (b.den : Int), a.den * b.num.toNat,
    Nat.mul_pos a.den_pos (int_toNat_pos_of_pos (pos_num_of_zero_lt hb))⟩

theorem eqv_refl (a : RatQ) : eqv a a := rfl

theorem eqv_symm {a b : RatQ} (h : eqv a b) : eqv b a := h.symm

theorem eqv_trans {a b c : RatQ} (hab : eqv a b) (hbc : eqv b c) : eqv a c := by
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc
      a.num * (c.den : Int) * (b.den : Int)
          = a.num * (b.den : Int) * (c.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
      _ = b.num * (a.den : Int) * (c.den : Int) := by rw [hab]
      _ = b.num * (c.den : Int) * (a.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
      _ = c.num * (b.den : Int) * (a.den : Int) := by rw [hbc]
      _ = c.num * (a.den : Int) * (b.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  have hbne : (b.den : Int) ≠ 0 := Int.ne_of_gt (den_int_pos b)
  exact Int.eq_of_mul_eq_mul_right hbne h1

theorem le_refl (a : RatQ) : le a a := Int.le_refl _

theorem le_of_eqv {a b : RatQ} (h : eqv a b) : le a b := by
  show a.num * (b.den : Int) ≤ b.num * (a.den : Int)
  rw [h]
  exact Int.le_refl _

theorem le_antisymm_eqv {a b : RatQ} (hab : le a b) (hba : le b a) : eqv a b :=
  Int.le_antisymm hab hba

theorem le_trans {a b c : RatQ} (hab : le a b) (hbc : le b c) : le a c := by
  have hcpos : (0 : Int) ≤ (c.den : Int) := den_int_nonneg c
  have hapos : (0 : Int) ≤ (a.den : Int) := den_int_nonneg a
  have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    int_mul_le_mul_of_nonneg_right hab hcpos
  have h2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    int_mul_le_mul_of_nonneg_right hbc hapos
  have hswap1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
  have hswap2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have hswap3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  have hcomb : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    rw [hswap1, ← hswap3]
    exact Int.le_trans h1 (by rw [hswap2]; exact h2)
  exact int_le_of_mul_le_mul_right hcomb (den_int_pos b)

theorem lt_of_lt_of_le {a b c : RatQ} (hab : lt a b) (hbc : le b c) : lt a c := by
  have hcpos : (0 : Int) < (c.den : Int) := den_int_pos c
  have hapos : (0 : Int) ≤ (a.den : Int) := den_int_nonneg a
  have h1 : a.num * (b.den : Int) * (c.den : Int) < b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_lt_mul_of_pos_right hab hcpos
  have h2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    int_mul_le_mul_of_nonneg_right hbc hapos
  have hswap1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
  have hswap2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have hswap3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  have hcomb : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by
    rw [hswap1, ← hswap3]
    exact Int.lt_of_lt_of_le h1 (by rw [hswap2]; exact h2)
  exact int_lt_of_mul_lt_mul_right hcomb (den_int_pos b)

theorem lt_of_le_of_lt {a b c : RatQ} (hab : le a b) (hbc : lt b c) : lt a c := by
  have hcpos : (0 : Int) ≤ (c.den : Int) := den_int_nonneg c
  have hapos : (0 : Int) < (a.den : Int) := den_int_pos a
  have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    int_mul_le_mul_of_nonneg_right hab hcpos
  have h2 : b.num * (c.den : Int) * (a.den : Int) < c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_lt_mul_of_pos_right hbc hapos
  have hswap1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
  have hswap2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have hswap3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  have hcomb : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by
    rw [hswap1, ← hswap3]
    exact Int.lt_of_le_of_lt h1 (by rw [hswap2]; exact h2)
  exact int_lt_of_mul_lt_mul_right hcomb (den_int_pos b)

theorem zero_le_iff (a : RatQ) : le zero a ↔ (0 : Int) ≤ a.num := by
  constructor
  · intro h
    have h' : (0 : Int) * (a.den : Int) ≤ a.num * ((1 : Nat) : Int) := h
    rw [Int.zero_mul, Int.natCast_one, Int.mul_one] at h'
    exact h'
  · intro h
    show (0 : Int) * (a.den : Int) ≤ a.num * ((1 : Nat) : Int)
    rw [Int.zero_mul, Int.natCast_one, Int.mul_one]
    exact h

theorem add_comm_eqv (a b : RatQ) : eqv (add a b) (add b a) := by
  show (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((b.den * a.den : Nat) : Int) =
       (b.num * (a.den : Int) + a.num * (b.den : Int)) * ((a.den * b.den : Nat) : Int)
  rw [Int.add_comm (a.num * (b.den : Int)), Nat.mul_comm b.den a.den]

theorem mul_comm_eqv (a b : RatQ) : eqv (mul a b) (mul b a) := by
  show (a.num * b.num) * ((b.den * a.den : Nat) : Int) =
       (b.num * a.num) * ((a.den * b.den : Nat) : Int)
  rw [Int.mul_comm a.num b.num, Nat.mul_comm b.den a.den]

theorem add_le_add {a b c d : RatQ} (hab : le a b) (hcd : le c d) :
    le (add a c) (add b d) := by
  show (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int) ≤
       (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
  have h1 : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) ≤
            b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) := by
    have hcdpos : (0 : Int) ≤ (c.den : Int) * (d.den : Int) :=
      int_mul_nonneg (den_int_nonneg c) (den_int_nonneg d)
    have hm := int_mul_le_mul_of_nonneg_right hab hcdpos
    have hlhs : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) =
                a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) :=
      int_mul4 a.num (c.den : Int) (b.den : Int) (d.den : Int)
    have hrhs : b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) =
                b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) := by
      rw [int_mul4 b.num (d.den : Int) (a.den : Int) (c.den : Int),
          Int.mul_comm (d.den : Int) (c.den : Int)]
    rw [hlhs, hrhs]
    exact hm
  have h2 : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) ≤
            d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) := by
    have habpos : (0 : Int) ≤ (a.den : Int) * (b.den : Int) :=
      int_mul_nonneg (den_int_nonneg a) (den_int_nonneg b)
    have hm := int_mul_le_mul_of_nonneg_right hcd habpos
    have hlhs : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) =
                c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by
      rw [Int.mul_comm (b.den : Int) (d.den : Int),
          int_mul4 c.num (a.den : Int) (d.den : Int) (b.den : Int)]
    have hrhs : d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) =
                d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by
      rw [Int.mul_comm (a.den : Int) (c.den : Int),
          int_mul4 d.num (b.den : Int) (c.den : Int) (a.den : Int),
          Int.mul_comm (b.den : Int) (a.den : Int)]
    rw [hlhs, hrhs]
    exact hm
  exact int_add_le_add h1 h2

theorem mul_nonneg {a b : RatQ} (ha : le zero a) (hb : le zero b) : le zero (mul a b) := by
  rw [zero_le_iff] at ha hb ⊢
  exact int_mul_nonneg ha hb

theorem mul_le_mul_of_nonneg_left {a b c : RatQ} (h : le a b) (hc : le zero c) :
    le (mul c a) (mul c b) := by
  have hcnum : (0 : Int) ≤ c.num := (zero_le_iff c).mp hc
  show (c.num * a.num) * ((c.den * b.den : Nat) : Int) ≤
       (c.num * b.num) * ((c.den * a.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul]
  have hcf : (0 : Int) ≤ c.num * (c.den : Int) := int_mul_nonneg hcnum (den_int_nonneg c)
  have hm := int_mul_le_mul_of_nonneg_left h hcf
  have hlhs : c.num * a.num * ((c.den : Int) * (b.den : Int)) =
              c.num * (c.den : Int) * (a.num * (b.den : Int)) :=
    int_mul4 c.num a.num (c.den : Int) (b.den : Int)
  have hrhs : c.num * b.num * ((c.den : Int) * (a.den : Int)) =
              c.num * (c.den : Int) * (b.num * (a.den : Int)) :=
    int_mul4 c.num b.num (c.den : Int) (a.den : Int)
  rw [hlhs, hrhs]
  exact hm

theorem mul_le_mul_of_nonneg_right {a b c : RatQ} (h : le a b) (hc : le zero c) :
    le (mul a c) (mul b c) := by
  have hleft := mul_le_mul_of_nonneg_left h hc
  exact le_trans (le_of_eqv (mul_comm_eqv a c))
    (le_trans hleft (le_of_eqv (mul_comm_eqv c b)))

theorem ratq_sq_nonneg (a : RatQ) : le zero (sq a) := by
  rw [zero_le_iff]
  exact int_sq_nonneg a.num

theorem abs_nonneg (a : RatQ) : le zero (abs a) := by
  rw [zero_le_iff]
  exact Int.natCast_nonneg a.num.natAbs

theorem ratq_am_gm (a b : RatQ) :
    le (mul (ofInt 2) (mul a b)) (add (sq a) (sq b)) := by
  show (2 * (a.num * b.num)) * ((a.den * a.den * (b.den * b.den) : Nat) : Int) ≤
       (a.num * a.num * ((b.den * b.den : Nat) : Int) +
        b.num * b.num * ((a.den * a.den : Nat) : Int)) * ((1 * (a.den * b.den) : Nat) : Int)
  have h1 : 2 * (a.num * (b.den : Int)) * (b.num * (a.den : Int)) ≤
            (a.num * (b.den : Int)) * (a.num * (b.den : Int)) +
            (b.num * (a.den : Int)) * (b.num * (a.den : Int)) :=
    int_am_gm (a.num * (b.den : Int)) (b.num * (a.den : Int))
  have hdenpos : (0 : Int) ≤ (a.den : Int) * (b.den : Int) :=
    int_mul_nonneg (den_int_nonneg a) (den_int_nonneg b)
  have h2 := int_mul_le_mul_of_nonneg_right h1 hdenpos
  have hlhs :
      (2 * (a.num * b.num)) * ((a.den * a.den * (b.den * b.den) : Nat) : Int) =
      2 * (a.num * (b.den : Int)) * (b.num * (a.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
    rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
    have haabb :
        ((a.den : Int) * (a.den : Int)) * ((b.den : Int) * (b.den : Int)) =
        ((b.den : Int) * (a.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
      rw [int_mul4 (a.den : Int) (a.den : Int) (b.den : Int) (b.den : Int),
          Int.mul_comm (a.den : Int) (b.den : Int)]
    rw [haabb, ← Int.mul_assoc]
    have hinner :
        2 * (a.num * b.num) * ((b.den : Int) * (a.den : Int)) =
        2 * (a.num * (b.den : Int)) * (b.num * (a.den : Int)) := by
      rw [Int.mul_assoc 2, int_mul4 a.num b.num (b.den : Int) (a.den : Int), ← Int.mul_assoc 2]
    rw [hinner]
  have hrhs :
      (a.num * a.num * ((b.den * b.den : Nat) : Int) +
       b.num * b.num * ((a.den * a.den : Nat) : Int)) * ((1 * (a.den * b.den) : Nat) : Int) =
      ((a.num * (b.den : Int)) * (a.num * (b.den : Int)) +
       (b.num * (a.den : Int)) * (b.num * (a.den : Int))) * ((a.den : Int) * (b.den : Int)) := by
    rw [Nat.one_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
    rw [int_mul4 a.num a.num (b.den : Int) (b.den : Int),
        int_mul4 b.num b.num (a.den : Int) (a.den : Int)]
  rw [hlhs, hrhs]
  exact h2

theorem lt_add_of_pos_right (a gap : RatQ) (hpos : lt zero gap) : lt a (add a gap) := by
  have hgnum : (0 : Int) < gap.num := pos_num_of_zero_lt hpos
  show a.num * ((a.den * gap.den : Nat) : Int) <
       (a.num * (gap.den : Int) + gap.num * (a.den : Int)) * (a.den : Int)
  rw [Int.natCast_mul, Int.add_mul]
  have heq : a.num * ((a.den : Int) * (gap.den : Int)) =
             a.num * (gap.den : Int) * (a.den : Int) := by
    rw [Int.mul_comm (a.den : Int) (gap.den : Int), ← Int.mul_assoc]
  rw [heq]
  have hterm : (0 : Int) < gap.num * (a.den : Int) * (a.den : Int) :=
    int_mul_pos (int_mul_pos hgnum (den_int_pos a)) (den_int_pos a)
  have hlt := Int.add_lt_add_left hterm (a.num * (gap.den : Int) * (a.den : Int))
  rw [Int.add_zero] at hlt
  exact hlt

end RatQ

end ConstellationCore
-- END AMALGAMATED MODULE: ConstellationCore.RatQ

-- ============================================================================
-- BEGIN AMALGAMATED MODULE: ConstellationCore.LinAlg (lean/ConstellationCore/LinAlg.lean)
-- sha256: 1d812649403145a43fb50382ac3b50e34a2cb134c7c35d78107b331fa9d75b87
-- ============================================================================
/-
  ConstellationCore.LinAlg — Pillar 2: Fin/Int/RatQ Sums, Dot Products, MatMul & Cauchy-Schwarz
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero sorryAx).
  Axiom ceiling: strictly <= {propext, Quot.sound}.
-/

namespace ConstellationCore.LinAlg

open ConstellationCore
open ConstellationCore.RatQ

/-! ### Finite Sums, Vector Operations & Matrix Multiplication -/

def sumFin : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f =>
    sumFin (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      f ⟨n, Nat.lt_succ_self n⟩

def sumFinRatQ : {n : Nat} → (Fin n → RatQ) → RatQ
  | 0, _ => RatQ.zero
  | n + 1, f =>
    RatQ.add (sumFinRatQ (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (f ⟨n, Nat.lt_succ_self n⟩)

def sumInt : List Int → Int
  | [] => 0
  | x :: xs => x + sumInt xs

def vecAdd {n : Nat} (u v : Fin n → Int) : Fin n → Int :=
  fun i => u i + v i

def vecScale {n : Nat} (c : Int) (u : Fin n → Int) : Fin n → Int :=
  fun i => c * u i

def dotInt {n : Nat} (u v : Fin n → Int) : Int :=
  sumFin (fun i => u i * v i)

def normSqInt {n : Nat} (u : Fin n → Int) : Int :=
  dotInt u u

def matMul {m k n : Nat} (A : Fin m → Fin k → Int) (B : Fin k → Fin n → Int) :
    Fin m → Fin n → Int :=
  fun i j => sumFin (fun t => A i t * B t j)

/-- Single-argument structural recursion list dot product (zero `Classical.choice`). -/
def dotIntList : List Int → List Int → Int
  | [], _ => 0
  | a :: as, bs =>
    match bs with
    | [] => 0
    | b :: bs' => a * b + dotIntList as bs'

def normSqIntList (xs : List Int) : Int :=
  dotIntList xs xs

def vecAddList : List Int → List Int → List Int
  | [], _ => []
  | a :: as, bs =>
    match bs with
    | [] => []
    | b :: bs' => (a + b) :: vecAddList as bs'

/-! ### `sumFin` & `sumInt` Algebraic Laws -/

theorem sumInt_append (xs ys : List Int) : sumInt (xs ++ ys) = sumInt xs + sumInt ys := by
  induction xs with
  | nil =>
    show sumInt ys = 0 + sumInt ys
    rw [Int.zero_add]
  | cons x xs ih =>
    show x + sumInt (xs ++ ys) = (x + sumInt xs) + sumInt ys
    rw [ih, Int.add_assoc]

theorem sumFin_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumFin (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩ =
         sumFin (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + g ⟨n, Nat.lt_succ_self n⟩
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨n, Nat.lt_succ_self n⟩]

theorem sumFin_add {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumFin (fun i : Fin n =>
           f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ + g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
         (f ⟨n, Nat.lt_succ_self n⟩ + g ⟨n, Nat.lt_succ_self n⟩) =
         (sumFin (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩) +
         (sumFin (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + g ⟨n, Nat.lt_succ_self n⟩)
    rw [ih]
    rw [Int.add_assoc, Int.add_left_comm (sumFin (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)),
        ← Int.add_assoc, ← Int.add_assoc]

theorem sumFin_sub {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i - g i) = sumFin f - sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumFin (fun i : Fin n =>
           f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ - g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
         (f ⟨n, Nat.lt_succ_self n⟩ - g ⟨n, Nat.lt_succ_self n⟩) =
         (sumFin (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩) -
         (sumFin (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + g ⟨n, Nat.lt_succ_self n⟩)
    rw [ih]
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add]
    rw [Int.add_assoc, Int.add_left_comm (-sumFin (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)),
        ← Int.add_assoc, ← Int.add_assoc]

theorem sumFin_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction n with
  | zero =>
    show (0 : Int) = c * 0
    rw [Int.mul_zero]
  | succ n ih =>
    show sumFin (fun i : Fin n => c * f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
         c * f ⟨n, Nat.lt_succ_self n⟩ =
         c * (sumFin (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
              f ⟨n, Nat.lt_succ_self n⟩)
    rw [ih, Int.mul_add]

theorem sumFin_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  induction n with
  | zero =>
    show (0 : Int) = 0 * c
    rw [Int.zero_mul]
  | succ n ih =>
    show sumFin (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ * c) +
         f ⟨n, Nat.lt_succ_self n⟩ * c =
         (sumFin (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
          f ⟨n, Nat.lt_succ_self n⟩) * c
    rw [ih, Int.add_mul]

theorem sumFin_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i, (0 : Int) ≤ f i) :
    (0 : Int) ≤ sumFin f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    show (0 : Int) ≤ sumFin (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
                     f ⟨n, Nat.lt_succ_self n⟩
    have h1 := ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have h2 := h ⟨n, Nat.lt_succ_self n⟩
    have hadd := int_add_le_add h1 h2
    rw [Int.add_zero] at hadd
    exact hadd

theorem sumFin_le_sum {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    show sumFin (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩ ≤
         sumFin (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + g ⟨n, Nat.lt_succ_self n⟩
    exact int_add_le_add (ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (h ⟨n, Nat.lt_succ_self n⟩)

theorem sumFin_swap {m n : Nat} (f : Fin m → Fin n → Int) :
    sumFin (fun i => sumFin (fun j => f i j)) =
    sumFin (fun j => sumFin (fun i => f i j)) := by
  induction m with
  | zero =>
    have hzero : ∀ k : Nat, sumFin (fun _ : Fin k => (0 : Int)) = 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ihk =>
        show sumFin (fun _ : Fin k => (0 : Int)) + 0 = 0
        rw [ihk, Int.add_zero]
    exact (hzero n).symm
  | succ m ihm =>
    show sumFin (fun i : Fin m => sumFin (fun j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)) +
         sumFin (fun j => f ⟨m, Nat.lt_succ_self m⟩ j) =
         sumFin (fun j =>
           sumFin (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j) +
           f ⟨m, Nat.lt_succ_self m⟩ j)
    rw [ihm (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)]
    exact (sumFin_add (fun j => sumFin (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j))
                      (fun j => f ⟨m, Nat.lt_succ_self m⟩ j)).symm

theorem sumFinRatQ_nonneg {n : Nat} {f : Fin n → RatQ} (h : ∀ i, RatQ.le RatQ.zero (f i)) :
    RatQ.le RatQ.zero (sumFinRatQ f) := by
  induction n with
  | zero => exact RatQ.le_refl RatQ.zero
  | succ n ih =>
    show RatQ.le RatQ.zero
      (RatQ.add (sumFinRatQ (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                (f ⟨n, Nat.lt_succ_self n⟩))
    have h1 := ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have h2 := h ⟨n, Nat.lt_succ_self n⟩
    exact RatQ.le_trans (RatQ.le_of_eqv (by show (0 : Int) * 1 = (0 * 1 + 0 * 1) * 1; rfl))
      (RatQ.add_le_add h1 h2)

/-! ### Inner Product, Norm & Exact Integer Cauchy-Schwarz (Lagrange Double Sum) -/

theorem dotInt_comm {n : Nat} (u v : Fin n → Int) : dotInt u v = dotInt v u :=
  sumFin_congr (fun i => Int.mul_comm (u i) (v i))

theorem dotInt_add_left {n : Nat} (u v w : Fin n → Int) :
    dotInt (vecAdd u v) w = dotInt u w + dotInt v w := by
  show sumFin (fun i => (u i + v i) * w i) = sumFin (fun i => u i * w i) + sumFin (fun i => v i * w i)
  rw [sumFin_congr (fun i => Int.add_mul (u i) (v i) (w i))]
  exact sumFin_add (fun i => u i * w i) (fun i => v i * w i)

theorem dotInt_scale_left {n : Nat} (c : Int) (u v : Fin n → Int) :
    dotInt (vecScale c u) v = c * dotInt u v := by
  show sumFin (fun i => c * u i * v i) = c * sumFin (fun i => u i * v i)
  rw [sumFin_congr (fun i => Int.mul_assoc c (u i) (v i))]
  exact sumFin_mul_left c (fun i => u i * v i)

theorem normSqInt_nonneg {n : Nat} (u : Fin n → Int) : (0 : Int) ≤ normSqInt u :=
  sumFin_nonneg (fun i => int_sq_nonneg (u i))

private theorem lagrange_term_expand (a b c d : Int) :
    (a * d - c * b) * (a * d - c * b) =
    (a * a) * (d * d) + (c * c) * (b * b) - 2 * ((a * b) * (c * d)) := by
  rw [int_sub_sq_expand]
  have h1 : (a * d) * (a * d) = (a * a) * (d * d) := int_mul4 a d a d
  have h2 : (c * b) * (c * b) = (c * c) * (b * b) := int_mul4 c b c b
  have h3 : 2 * (a * d) * (c * b) = 2 * ((a * b) * (c * d)) := by
    rw [Int.mul_assoc 2, Int.mul_comm c b, int_mul4 a d b c, Int.mul_comm d c]
  rw [h1, h2, h3]

theorem lagrange_identity {n : Nat} (u v : Fin n → Int) :
    sumFin (fun i => sumFin (fun j =>
      (u i * v j - u j * v i) * (u i * v j - u j * v i))) =
    2 * (normSqInt u * normSqInt v - dotInt u v * dotInt u v) := by
  have hexp :
      sumFin (fun i => sumFin (fun j =>
        (u i * v j - u j * v i) * (u i * v j - u j * v i))) =
      sumFin (fun i => sumFin (fun j =>
        ((u i * u i) * (v j * v j) + (u j * u j) * (v i * v i)) -
        2 * ((u i * v i) * (u j * v j)))) :=
    sumFin_congr (fun i => sumFin_congr (fun j => lagrange_term_expand (u i) (v i) (u j) (v j)))
  rw [hexp]
  have hsplit1 :
      sumFin (fun i => sumFin (fun j =>
        ((u i * u i) * (v j * v j) + (u j * u j) * (v i * v i)) -
        2 * ((u i * v i) * (u j * v j)))) =
      (sumFin (fun i => sumFin (fun j => (u i * u i) * (v j * v j))) +
       sumFin (fun i => sumFin (fun j => (u j * u j) * (v i * v i)))) -
      sumFin (fun i => sumFin (fun j => 2 * ((u i * v i) * (u j * v j)))) := by
    rw [sumFin_congr (fun i =>
      sumFin_sub (fun j => (u i * u i) * (v j * v j) + (u j * u j) * (v i * v i))
                 (fun j => 2 * ((u i * v i) * (u j * v j))))]
    rw [sumFin_sub]
    rw [sumFin_congr (fun i =>
      sumFin_add (fun j => (u i * u i) * (v j * v j))
                 (fun j => (u j * u j) * (v i * v i)))]
    rw [sumFin_add]
  rw [hsplit1]
  have ht1 : sumFin (fun i => sumFin (fun j => (u i * u i) * (v j * v j))) =
             normSqInt u * normSqInt v := by
    rw [sumFin_congr (fun i => sumFin_mul_left (u i * u i) (fun j => v j * v j))]
    exact sumFin_mul_right (fun i => u i * u i) (normSqInt v)
  have ht2 : sumFin (fun i => sumFin (fun j => (u j * u j) * (v i * v i))) =
             normSqInt u * normSqInt v := by
    rw [sumFin_swap (fun i j => (u j * u j) * (v i * v i))]
    exact ht1
  have ht3 : sumFin (fun i => sumFin (fun j => 2 * ((u i * v i) * (u j * v j)))) =
             2 * (dotInt u v * dotInt u v) := by
    rw [sumFin_congr (fun i => sumFin_mul_left 2 (fun j => (u i * v i) * (u j * v j)))]
    rw [sumFin_mul_left 2]
    rw [sumFin_congr (fun i => sumFin_mul_left (u i * v i) (fun j => u j * v j))]
    rw [sumFin_mul_right (fun i => u i * v i) (sumFin (fun j => u j * v j))]
    rfl
  rw [ht1, ht2, ht3]
  have h2x : normSqInt u * normSqInt v + normSqInt u * normSqInt v =
             2 * (normSqInt u * normSqInt v) := by
    have h11 : (2 : Int) = 1 + 1 := rfl
    rw [h11, Int.add_mul, Int.one_mul]
  rw [h2x, ← Int.mul_sub]

/-- Exact integer Cauchy-Schwarz proved constructively via Lagrange's double sum (`0` choice). -/
theorem cauchy_schwarz_int {n : Nat} (u v : Fin n → Int) :
    dotInt u v * dotInt u v ≤ normSqInt u * normSqInt v := by
  have hnn : (0 : Int) ≤
      sumFin (fun i => sumFin (fun j =>
        (u i * v j - u j * v i) * (u i * v j - u j * v i))) :=
    sumFin_nonneg (fun i => sumFin_nonneg (fun j => int_sq_nonneg _))
  rw [lagrange_identity u v] at hnn
  have h2 : (0 : Int) * 2 ≤ (normSqInt u * normSqInt v - dotInt u v * dotInt u v) * 2 := by
    rw [Int.zero_mul, Int.mul_comm _ 2]
    exact hnn
  have hsub : (0 : Int) ≤ normSqInt u * normSqInt v - dotInt u v * dotInt u v :=
    int_le_of_mul_le_mul_right h2 (by decide : (0 : Int) < 2)
  exact Int.sub_nonneg.mp hsub

theorem matMul_scale_left {m k n : Nat} (c : Int)
    (A : Fin m → Fin k → Int) (B : Fin k → Fin n → Int) :
    ∀ i j, matMul (fun r t => c * A r t) B i j = c * matMul A B i j := by
  intro i j
  show sumFin (fun t => c * A i t * B t j) = c * sumFin (fun t => A i t * B t j)
  rw [sumFin_congr (fun t => Int.mul_assoc c (A i t) (B t j))]
  exact sumFin_mul_left c (fun t => A i t * B t j)

end ConstellationCore.LinAlg
-- END AMALGAMATED MODULE: ConstellationCore.LinAlg

-- ============================================================================
-- BEGIN AMALGAMATED MODULE: ConstellationCore.CertComb (lean/ConstellationCore/CertComb.lean)
-- sha256: 0a6235189dd39d11fb99a6095ec9076205c4eca0c36343d4223491e80fdab61d
-- ============================================================================
/-
  ConstellationCore.CertComb — Pillar 3: Decidable Certificate & Witness Soundness Combinators
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero sorryAx).
  Axiom ceiling: strictly <= {propext, Quot.sound}.
-/

namespace ConstellationCore.CertComb

open ConstellationCore
open ConstellationCore.RatQ

/-! ### Constructive Structural Certificate Checkers -/

def checkAll {α : Type u} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && checkAll p xs

def checkAllPairs {α : Type u} (p : α → α → Bool) (xs : List α) : Bool :=
  checkAll (fun x => checkAll (fun y => p x y) xs) xs

def checkAllDistinctPairs {α : Type u} (p : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs => checkAll (p x) xs && checkAllDistinctPairs p xs

def witnessAllNonzero (xs : List Int) : Bool :=
  checkAll (fun x => decide (x ≠ 0)) xs

def checkMargin (lo hi gap : RatQ) : Bool :=
  decide (RatQ.le (RatQ.add lo gap) hi)

def checkAllMargins (gap : RatQ) (pairs : List (RatQ × RatQ)) : Bool :=
  checkAll (fun pr => checkMargin pr.1 pr.2 gap) pairs

/-! ### Soundness & Completeness Bridges (Zero `Classical.choice`) -/

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => exact Bool.noConfusion h

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => exact Bool.noConfusion h

theorem checkAll_sound {α : Type u} (p : α → Bool) (xs : List α)
    (h : checkAll p xs = true) : ∀ x, x ∈ xs → p x = true := by
  induction xs with
  | nil =>
    intro x hx
    cases hx
  | cons hd tl ih =>
    intro x hx
    have hhd : p hd = true := bool_and_left h
    have htl : checkAll p tl = true := bool_and_right h
    cases hx with
    | head => exact hhd
    | tail _ hmem => exact ih htl x hmem

theorem checkAll_complete {α : Type u} (p : α → Bool) (xs : List α)
    (h : ∀ x, x ∈ xs → p x = true) : checkAll p xs = true := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    show (p hd && checkAll p tl) = true
    have hhd : p hd = true := h hd (List.Mem.head tl)
    have htl : checkAll p tl = true := ih (fun x hx => h x (List.Mem.tail hd hx))
    rw [hhd, htl]
    rfl

theorem checkAll_iff {α : Type u} (p : α → Bool) (xs : List α) :
    checkAll p xs = true ↔ ∀ x, x ∈ xs → p x = true :=
  ⟨checkAll_sound p xs, checkAll_complete p xs⟩

theorem checkAllPairs_sound {α : Type u} (p : α → α → Bool) (xs : List α)
    (h : checkAllPairs p xs = true) :
    ∀ x, x ∈ xs → ∀ y, y ∈ xs → p x y = true := by
  intro x hx y hy
  have hrow : checkAll (fun z => p x z) xs = true :=
    checkAll_sound (fun a => checkAll (fun b => p a b) xs) xs h x hx
  exact checkAll_sound (fun z => p x z) xs hrow y hy

theorem checkAllDistinctPairs_sound {α : Type u} (p : α → α → Bool) (xs : List α)
    (h : checkAllDistinctPairs p xs = true) :
    ∀ a tl, xs = a :: tl → (∀ b, b ∈ tl → p a b = true) ∧ checkAllDistinctPairs p tl = true := by
  intro a tl heq
  rw [heq] at h
  exact ⟨checkAll_sound (p a) tl (bool_and_left h), bool_and_right h⟩

theorem witnessAllNonzero_sound (xs : List Int)
    (h : witnessAllNonzero xs = true) : ∀ x, x ∈ xs → x ≠ 0 := by
  intro x hx
  have hd : decide (x ≠ 0) = true :=
    checkAll_sound (fun z => decide (z ≠ 0)) xs h x hx
  exact of_decide_eq_true hd

theorem checkMargin_sound (lo hi gap : RatQ)
    (h : checkMargin lo hi gap = true) : RatQ.le (RatQ.add lo gap) hi :=
  of_decide_eq_true h

theorem checkMargin_strict {lo hi gap : RatQ}
    (h : checkMargin lo hi gap = true) (hpos : RatQ.lt RatQ.zero gap) :
    RatQ.lt lo hi :=
  RatQ.lt_of_lt_of_le (RatQ.lt_add_of_pos_right lo gap hpos) (checkMargin_sound lo hi gap h)

theorem checkAllMargins_sound (gap : RatQ) (pairs : List (RatQ × RatQ))
    (h : checkAllMargins gap pairs = true) :
    ∀ pr, pr ∈ pairs → RatQ.le (RatQ.add pr.1 gap) pr.2 := by
  intro pr hmem
  have hm : checkMargin pr.1 pr.2 gap = true :=
    checkAll_sound (fun (p : RatQ × RatQ) => checkMargin p.1 p.2 gap) pairs h pr hmem
  exact checkMargin_sound pr.1 pr.2 gap hm

end ConstellationCore.CertComb
-- END AMALGAMATED MODULE: ConstellationCore.CertComb

-- ============================================================================
-- BEGIN AMALGAMATED MODULE: ConstellationCore.Protocol (lean/ConstellationCore/Protocol.lean)
-- sha256: 2d7e0f52b7756870c0a2999ee96d8db4a5026ab349b7d9496e350d8a5c1112ab
-- ============================================================================
/-
  ConstellationCore.Protocol — Pillar 4: Transition-System Safety, Epoch Monotonicity,
  Finite Pigeonhole Quorum Intersection & Exact Rational Finite-Info Tangent Bounds.
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero sorryAx).
  Axiom ceiling: strictly <= {propext, Quot.sound}.
-/

namespace ConstellationCore.Protocol

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg

/-! ### Transition Systems & Reachability Invariant Induction -/

structure TransSys (S : Type u) where
  init : S → Prop
  step : S → S → Prop

inductive Reachable {S : Type u} (sys : TransSys S) : S → Prop where
  | init {s : S} : sys.init s → Reachable sys s
  | step {s s' : S} : Reachable sys s → sys.step s s' → Reachable sys s'

def InvPreserved {S : Type u} (sys : TransSys S) (Inv : S → Prop) : Prop :=
  (∀ s, sys.init s → Inv s) ∧ (∀ s s', Inv s → sys.step s s' → Inv s')

theorem inv_holds_all_reachable {S : Type u} (sys : TransSys S) (Inv : S → Prop)
    (h : InvPreserved sys Inv) : ∀ s, Reachable sys s → Inv s := by
  intro s hr
  induction hr with
  | init hinit => exact h.1 _ hinit
  | step _ hstep ih => exact h.2 _ _ ih hstep

/-! ### Monotone Epoch / Nonce Anti-Rollback (`EpochMono`) -/

def EpochMono {S : Type u} (sys : TransSys S) (epoch : S → Nat) : Prop :=
  ∀ s s', sys.step s s' → epoch s ≤ epoch s'

inductive ReachableFrom {S : Type u} (sys : TransSys S) (s0 : S) : S → Prop where
  | refl : ReachableFrom sys s0 s0
  | step {s s' : S} : ReachableFrom sys s0 s → sys.step s s' → ReachableFrom sys s0 s'

theorem epoch_mono_reachable {S : Type u} (sys : TransSys S) (epoch : S → Nat)
    (hmono : EpochMono sys epoch) {s0 s : S} (hr : ReachableFrom sys s0 s) :
    epoch s0 ≤ epoch s := by
  induction hr with
  | refl => exact Nat.le_refl (epoch s0)
  | step _ hstep ih => exact Nat.le_trans ih (hmono _ _ hstep)

theorem epoch_no_rollback {S : Type u} (sys : TransSys S) (epoch : S → Nat)
    (hmono : EpochMono sys epoch) {s0 s : S} (hr : ReachableFrom sys s0 s)
    (hlt : epoch s < epoch s0) : False :=
  Nat.not_lt_of_ge (epoch_mono_reachable sys epoch hmono hr) hlt

/-! ### Finite Pigeonhole Quorum Intersection on `Fin n` Decidable Bitsets -/

def boolBit (b : Bool) : Nat :=
  match b with
  | true => 1
  | false => 0

def countFin : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, p =>
    countFin (fun i : Fin n => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      boolBit (p ⟨n, Nat.lt_succ_self n⟩)

private theorem boolBit_le_one (b : Bool) : boolBit b ≤ 1 := by
  cases b with
  | true => exact Nat.le_refl 1
  | false => exact Nat.zero_le 1

private theorem boolBit_union_inter (a b : Bool) :
    boolBit (a || b) + boolBit (a && b) = boolBit a + boolBit b := by
  cases a <;> cases b <;> rfl

theorem countFin_le {n : Nat} (p : Fin n → Bool) : countFin p ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    show countFin (fun i : Fin n => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
         boolBit (p ⟨n, Nat.lt_succ_self n⟩) ≤ n + 1
    exact Nat.add_le_add (ih _) (boolBit_le_one _)

theorem countFin_union_inter {n : Nat} (p q : Fin n → Bool) :
    countFin (fun i => p i || q i) + countFin (fun i => p i && q i) =
    countFin p + countFin q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (countFin (fun i : Fin n => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ||
                                     q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
          boolBit (p ⟨n, Nat.lt_succ_self n⟩ || q ⟨n, Nat.lt_succ_self n⟩)) +
         (countFin (fun i : Fin n => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ &&
                                     q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
          boolBit (p ⟨n, Nat.lt_succ_self n⟩ && q ⟨n, Nat.lt_succ_self n⟩)) =
         (countFin (fun i : Fin n => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
          boolBit (p ⟨n, Nat.lt_succ_self n⟩)) +
         (countFin (fun i : Fin n => q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
          boolBit (q ⟨n, Nat.lt_succ_self n⟩))
    have hsub := ih (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                    (fun i => q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have hbit := boolBit_union_inter (p ⟨n, Nat.lt_succ_self n⟩) (q ⟨n, Nat.lt_succ_self n⟩)
    have hlhs :
        ∀ a b c d : Nat, (a + b) + (c + d) = (a + c) + (b + d) := by
      intro a b c d
      rw [Nat.add_assoc a b (c + d), Nat.add_left_comm b c d, ← Nat.add_assoc a c (b + d)]
    exact Eq.trans (hlhs _ _ _ _) (Eq.trans (by rw [hsub, hbit]) (hlhs _ _ _ _).symm)

theorem exists_of_countFin_pos {n : Nat} (p : Fin n → Bool) (h : 0 < countFin p) :
    ∃ i : Fin n, p i = true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero 0 h)
  | succ n ih =>
    cases hlast : p ⟨n, Nat.lt_succ_self n⟩ with
    | true => exact ⟨⟨n, Nat.lt_succ_self n⟩, hlast⟩
    | false =>
      have hprev : 0 < countFin (fun i : Fin n => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
        have heq : countFin p =
            countFin (fun i : Fin n => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + 0 := by
          show countFin (fun i : Fin n => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
               boolBit (p ⟨n, Nat.lt_succ_self n⟩) = _
          rw [hlast]
          rfl
        rw [heq, Nat.add_zero] at h
        exact h
      match ih (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) hprev with
      | ⟨j, hj⟩ => exact ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hj⟩

/-- Finite pigeonhole quorum intersection (`2 * q > n -> ∃ v, Q1 v ∧ Q2 v`, `0` choice). -/
theorem quorum_intersection {n q : Nat} (Q1 Q2 : Fin n → Bool)
    (h1 : q ≤ countFin Q1) (h2 : q ≤ countFin Q2) (hmaj : n < 2 * q) :
    ∃ v : Fin n, Q1 v = true ∧ Q2 v = true := by
  have h2q : 2 * q = q + q := by
    rw [Nat.succ_mul 1 q, Nat.one_mul]
  have hsum : n < countFin Q1 + countFin Q2 := by
    rw [h2q] at hmaj
    exact Nat.lt_of_lt_of_le hmaj (Nat.add_le_add h1 h2)
  have hu : countFin (fun i => Q1 i || Q2 i) ≤ n := countFin_le _
  have hgt : countFin (fun i => Q1 i || Q2 i) <
             countFin (fun i => Q1 i || Q2 i) + countFin (fun i => Q1 i && Q2 i) := by
    rw [countFin_union_inter Q1 Q2]
    exact Nat.lt_of_le_of_lt hu hsum
  have hinter_pos : 0 < countFin (fun i => Q1 i && Q2 i) := by
    cases hk : countFin (fun i => Q1 i && Q2 i) with
    | zero =>
      rw [hk, Nat.add_zero] at hgt
      exact False.elim (Nat.lt_irrefl _ hgt)
    | succ k => exact Nat.zero_lt_succ k
  match exists_of_countFin_pos (fun i => Q1 i && Q2 i) hinter_pos with
  | ⟨v, hv⟩ =>
    cases hq1 : Q1 v with
    | false =>
      rw [hq1] at hv
      exact False.elim (Bool.noConfusion hv)
    | true =>
      rw [hq1] at hv
      exact ⟨v, hq1, hv⟩

/-! ### Exact Rational Finite-Info / Padé Log & Gibbs / Chi-Square Tangent Bounds -/

/-- Exact rational lower tangent `x / (1 + x)` for `x ≥ 0`. -/
def logLowerNonneg (x : RatQ) : RatQ :=
  ⟨x.num, x.num.toNat + x.den, Nat.add_pos_right x.num.toNat x.den_pos⟩

/-- Exact rational `[1,1]` Padé approximation `2x / (2 + x)` for `x ≥ 0`. -/
def padeLogNonneg (x : RatQ) : RatQ :=
  ⟨2 * x.num, x.num.toNat + 2 * x.den,
    Nat.add_pos_right x.num.toNat (Nat.mul_pos (by decide : 0 < 2) x.den_pos)⟩

/-- Exact rational bracket `x / (1 + x) ≤ 2x / (2 + x) ≤ x` for all `x ≥ 0` (`0` choice). -/
theorem log_tangent_sandwich (x : RatQ) (hx : RatQ.le RatQ.zero x) :
    RatQ.le (logLowerNonneg x) (padeLogNonneg x) ∧ RatQ.le (padeLogNonneg x) x := by
  have hxnum : (0 : Int) ≤ x.num := (RatQ.zero_le_iff x).mp hx
  have htoNat : (x.num.toNat : Int) = x.num := Int.toNat_of_nonneg hxnum
  have hsq : (0 : Int) ≤ x.num * x.num := int_sq_nonneg x.num
  have h11 : (2 : Int) = 1 + 1 := rfl
  have h2cast : ((2 : Nat) : Int) = 2 := rfl
  constructor
  · show x.num * ((x.num.toNat + 2 * x.den : Nat) : Int) ≤
         (2 * x.num) * ((x.num.toNat + x.den : Nat) : Int)
    rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul, h2cast, htoNat]
    rw [Int.mul_add, Int.mul_add]
    have hleft : x.num * (2 * (x.den : Int)) = 2 * x.num * (x.den : Int) := by
      rw [← Int.mul_assoc, Int.mul_comm x.num 2]
    have hright : 2 * x.num * x.num = x.num * x.num + x.num * x.num := by
      rw [h11, Int.add_mul, Int.one_mul, Int.add_mul]
    rw [hleft, hright]
    have hstep := Int.add_le_add_left hsq (x.num * x.num)
    rw [Int.add_zero] at hstep
    exact Int.add_le_add_right hstep (2 * x.num * (x.den : Int))
  · show (2 * x.num) * (x.den : Int) ≤
         x.num * ((x.num.toNat + 2 * x.den : Nat) : Int)
    rw [Int.natCast_add, Int.natCast_mul, h2cast, htoNat, Int.mul_add]
    have hleft : x.num * (2 * (x.den : Int)) = 2 * x.num * (x.den : Int) := by
      rw [← Int.mul_assoc, Int.mul_comm x.num 2]
    rw [hleft]
    have hstep := Int.add_le_add_right hsq (2 * x.num * (x.den : Int))
    rw [Int.zero_add] at hstep
    exact hstep

/-- Exact rational Pearson chi-square term `(p - q)^2 / q` for `q > 0`. -/
def chiSqTerm (p q : RatQ) (hq : RatQ.lt RatQ.zero q) : RatQ :=
  RatQ.divPos (RatQ.sq (RatQ.sub p q)) q hq

theorem chiSqTerm_nonneg (p q : RatQ) (hq : RatQ.lt RatQ.zero q) :
    RatQ.le RatQ.zero (chiSqTerm p q hq) := by
  rw [RatQ.zero_le_iff]
  show (0 : Int) ≤ (RatQ.sub p q).num * (RatQ.sub p q).num * (q.den : Int)
  exact int_mul_nonneg (int_sq_nonneg _) (RatQ.den_int_nonneg q)

/-- Exact rational finite-info Gibbs/chi-square divergence sum over `Fin n` is non-negative. -/
def chiSqFin {n : Nat} (p q : Fin n → RatQ) (hq : ∀ i, RatQ.lt RatQ.zero (q i)) : RatQ :=
  sumFinRatQ (fun i => chiSqTerm (p i) (q i) (hq i))

theorem chiSqFin_nonneg {n : Nat} (p q : Fin n → RatQ) (hq : ∀ i, RatQ.lt RatQ.zero (q i)) :
    RatQ.le RatQ.zero (chiSqFin p q hq) :=
  sumFinRatQ_nonneg (fun i => chiSqTerm_nonneg (p i) (q i) (hq i))

end ConstellationCore.Protocol
-- END AMALGAMATED MODULE: ConstellationCore.Protocol

-- ============================================================================
-- BEGIN AMALGAMATED MODULE: ConstellationCore.CryptoPrim (lean/ConstellationCore/CryptoPrim.lean)
-- sha256: 7e820efdc25f03c0f32fe8b54868577960e60fa44c9c7a221c7e1ce24c59e756
-- ============================================================================
/-
  ConstellationCore.CryptoPrim — Pillar 5: UInt32/UInt64 Overflow Guards, Multi-Limb
  Value Preservation & Executable Pure-Init SHA-256 (NIST FIPS 180-4).
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero sorryAx).
  Axiom ceiling: strictly <= {propext, Quot.sound} (SHA-256 NIST proofs: literally []).
-/

namespace ConstellationCore.CryptoPrim

/-! ### Checked `UInt32` / `UInt64` Non-Overflow & Multi-Limb Arithmetic -/

def POW32 : Nat := 4294967296
def POW64 : Nat := 18446744073709551616

def addNoOverflowU32 (a b : UInt32) : Bool :=
  decide (a.toNat + b.toNat < POW32)

def addNoOverflowU64 (a b : UInt64) : Bool :=
  decide (a.toNat + b.toNat < POW64)

theorem addNoOverflowU32_sound (a b : UInt32) (h : addNoOverflowU32 a b = true) :
    (a + b).toNat = a.toNat + b.toNat := by
  have hlt : a.toNat + b.toNat < 2 ^ 32 := of_decide_eq_true h
  rw [UInt32.toNat_add, Nat.mod_eq_of_lt hlt]

theorem addNoOverflowU64_sound (a b : UInt64) (h : addNoOverflowU64 a b = true) :
    (a + b).toNat = a.toNat + b.toNat := by
  have hlt : a.toNat + b.toNat < 2 ^ 64 := of_decide_eq_true h
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt hlt]

/-- Two-limb radix value `lo + hi * radix`. -/
def limbVal2 (radix lo hi : Nat) : Nat := lo + hi * radix

/-- Two-limb addition with carry propagation modulo `radix`. -/
def limbAdd2 (radix lo1 hi1 lo2 hi2 : Nat) : Nat × Nat :=
  let s := lo1 + lo2
  (s % radix, hi1 + hi2 + s / radix)

theorem limbVal2_add (radix lo1 hi1 lo2 hi2 : Nat) :
    limbVal2 radix (limbAdd2 radix lo1 hi1 lo2 hi2).1 (limbAdd2 radix lo1 hi1 lo2 hi2).2 =
    limbVal2 radix lo1 hi1 + limbVal2 radix lo2 hi2 := by
  show (lo1 + lo2) % radix + (hi1 + hi2 + (lo1 + lo2) / radix) * radix =
       (lo1 + hi1 * radix) + (lo2 + hi2 * radix)
  rw [Nat.add_mul (hi1 + hi2) ((lo1 + lo2) / radix) radix]
  rw [Nat.add_mul hi1 hi2 radix]
  rw [← Nat.add_assoc ((lo1 + lo2) % radix), Nat.add_comm ((lo1 + lo2) % radix)]
  rw [Nat.add_assoc (hi1 * radix + hi2 * radix)]
  have hdm : (lo1 + lo2) % radix + (lo1 + lo2) / radix * radix = lo1 + lo2 := by
    rw [Nat.mul_comm ((lo1 + lo2) / radix) radix, Nat.add_comm]
    exact Nat.div_add_mod (lo1 + lo2) radix
  rw [hdm, Nat.add_comm (hi1 * radix + hi2 * radix) (lo1 + lo2)]
  rw [Nat.add_assoc lo1 lo2 (hi1 * radix + hi2 * radix)]
  rw [Nat.add_left_comm lo2 (hi1 * radix) (hi2 * radix)]
  rw [← Nat.add_assoc lo1 (hi1 * radix) (lo2 + hi2 * radix)]

theorem limbVal2_u32_add (lo1 hi1 lo2 hi2 : Nat) :
    limbVal2 POW32 (limbAdd2 POW32 lo1 hi1 lo2 hi2).1 (limbAdd2 POW32 lo1 hi1 lo2 hi2).2 =
    limbVal2 POW32 lo1 hi1 + limbVal2 POW32 lo2 hi2 :=
  limbVal2_add POW32 lo1 hi1 lo2 hi2

theorem limbVal2_u64_add (lo1 hi1 lo2 hi2 : Nat) :
    limbVal2 POW64 (limbAdd2 POW64 lo1 hi1 lo2 hi2).1 (limbAdd2 POW64 lo1 hi1 lo2 hi2).2 =
    limbVal2 POW64 lo1 hi1 + limbVal2 POW64 lo2 hi2 :=
  limbVal2_add POW64 lo1 hi1 lo2 hi2

/-! ### Executable Pure-`Init` SHA-256 (NIST FIPS 180-4, Zero `Classical.choice`) -/

abbrev Word32 := Nat

def MOD32 : Nat := 4294967296

def add32 (a b : Word32) : Word32 := (a + b) % MOD32

def rotr32 (x n : Nat) : Word32 :=
  let w := x % MOD32
  let k := n % 32
  let d := 2 ^ k
  let s := 2 ^ (32 - k)
  (w / d) + (w % d) * s

def shr32 (x n : Nat) : Word32 :=
  (x % MOD32) / (2 ^ n)

def chNibble (x y z : Nat) : Nat :=
  let b0 := (x % 2) * (y % 2) + (1 - x % 2) * (z % 2)
  let x1 := x / 2; let y1 := y / 2; let z1 := z / 2
  let b1 := (x1 % 2) * (y1 % 2) + (1 - x1 % 2) * (z1 % 2)
  let x2 := x1 / 2; let y2 := y1 / 2; let z2 := z1 / 2
  let b2 := (x2 % 2) * (y2 % 2) + (1 - x2 % 2) * (z2 % 2)
  let x3 := x2 / 2; let y3 := y2 / 2; let z3 := z2 / 2
  let b3 := (x3 % 2) * (y3 % 2) + (1 - x3 % 2) * (z3 % 2)
  b0 + 2 * b1 + 4 * b2 + 8 * b3

def chRec : Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _, acc => acc
  | k + 1, x, y, z, p, acc =>
    chRec k (x / 16) (y / 16) (z / 16) (p * 16) (acc + chNibble x y z * p)

def ch (x y z : Word32) : Word32 := chRec 8 x y z 1 0

def majNibble (x y z : Nat) : Nat :=
  let b0 := (x % 2 + y % 2 + z % 2) / 2
  let x1 := x / 2; let y1 := y / 2; let z1 := z / 2
  let b1 := (x1 % 2 + y1 % 2 + z1 % 2) / 2
  let x2 := x1 / 2; let y2 := y1 / 2; let z2 := z1 / 2
  let b2 := (x2 % 2 + y2 % 2 + z2 % 2) / 2
  let x3 := x2 / 2; let y3 := y2 / 2; let z3 := z2 / 2
  let b3 := (x3 % 2 + y3 % 2 + z3 % 2) / 2
  b0 + 2 * b1 + 4 * b2 + 8 * b3

def majRec : Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _, acc => acc
  | k + 1, x, y, z, p, acc =>
    majRec k (x / 16) (y / 16) (z / 16) (p * 16) (acc + majNibble x y z * p)

def maj (x y z : Word32) : Word32 := majRec 8 x y z 1 0

def xor3Nibble (x y z : Nat) : Nat :=
  let b0 := (x % 2 + y % 2 + z % 2) % 2
  let x1 := x / 2; let y1 := y / 2; let z1 := z / 2
  let b1 := (x1 % 2 + y1 % 2 + z1 % 2) % 2
  let x2 := x1 / 2; let y2 := y1 / 2; let z2 := z1 / 2
  let b2 := (x2 % 2 + y2 % 2 + z2 % 2) % 2
  let x3 := x2 / 2; let y3 := y2 / 2; let z3 := z2 / 2
  let b3 := (x3 % 2 + y3 % 2 + z3 % 2) % 2
  b0 + 2 * b1 + 4 * b2 + 8 * b3

def xor3Rec : Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _, acc => acc
  | k + 1, x, y, z, p, acc =>
    xor3Rec k (x / 16) (y / 16) (z / 16) (p * 16) (acc + xor3Nibble x y z * p)

def xor3 (x y z : Word32) : Word32 := xor3Rec 8 x y z 1 0

def capSigma0 (x : Word32) : Word32 := xor3 (rotr32 x 2) (rotr32 x 13) (rotr32 x 22)
def capSigma1 (x : Word32) : Word32 := xor3 (rotr32 x 6) (rotr32 x 11) (rotr32 x 25)
def sigma0 (x : Word32) : Word32 := xor3 (rotr32 x 7) (rotr32 x 18) (shr32 x 3)
def sigma1 (x : Word32) : Word32 := xor3 (rotr32 x 17) (rotr32 x 19) (shr32 x 10)

/-- 64 NIST FIPS 180-4 SHA-256 round constants `K[0..63]`. -/
def sha256K : List Word32 :=
  [ 0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2 ]

/-- Fixed-width 8-word SHA-256 digest (`0`-axiom `DecidableEq`). -/
structure Digest256 where
  h0 : Word32
  h1 : Word32
  h2 : Word32
  h3 : Word32
  h4 : Word32
  h5 : Word32
  h6 : Word32
  h7 : Word32
  deriving DecidableEq

/-- NIST FIPS 180-4 SHA-256 initial hash state `H^(0)`. -/
def sha256IV : Digest256 :=
  { h0 := 0x6a09e667, h1 := 0xbb67ae85, h2 := 0x3c6ef372, h3 := 0xa54ff53a,
    h4 := 0x510e527f, h5 := 0x9b05688c, h6 := 0x1f83d9ab, h7 := 0x5be0cd19 }

/-- Structural list index with `0` default (avoids `List.getD` `Classical.choice`). -/
def listGet0 : List Word32 → Nat → Word32
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => listGet0 xs n

def nextScheduleWord (acc : List Word32) : Word32 :=
  let w2 := listGet0 acc 1
  let w7 := listGet0 acc 6
  let w15 := listGet0 acc 14
  let w16 := listGet0 acc 15
  add32 (add32 (sigma1 w2) w7) (add32 (sigma0 w15) w16)

def expandLoop (nextW : List Word32 → Word32) : Nat → List Word32 → List Word32
  | 0, acc => acc.reverse
  | rem + 1, acc => expandLoop nextW rem (nextW acc :: acc)

/-- Expand 16 big-endian words (passed in reverse order `[W15, ..., W0]`) to 64 words. -/
def expandScheduleRev : Nat → List Word32 → List Word32 :=
  expandLoop nextScheduleWord

def compressRound (k w : Word32) (st : Digest256) : Digest256 :=
  let t1 := add32 (add32 (add32 st.h7 (capSigma1 st.h4)) (ch st.h4 st.h5 st.h6)) (add32 k w)
  let t2 := add32 (capSigma0 st.h0) (maj st.h0 st.h1 st.h2)
  { h0 := add32 t1 t2,
    h1 := st.h0,
    h2 := st.h1,
    h3 := st.h2,
    h4 := add32 st.h3 t1,
    h5 := st.h4,
    h6 := st.h5,
    h7 := st.h6 }

def foldRounds (step : Word32 → Word32 → Digest256 → Digest256) :
    List Word32 → List Word32 → Digest256 → Digest256
  | [], _, st => st
  | k :: ks, ws, st =>
    match ws with
    | [] => st
    | w :: ws' => foldRounds step ks ws' (step k w st)

def compressRounds : List Word32 → List Word32 → Digest256 → Digest256 :=
  foldRounds compressRound

/-- Compress one 16-word (512-bit) big-endian message block into the SHA-256 state. -/
def compressBlock (st : Digest256) (blockWords : List Word32) : Digest256 :=
  let schedule := expandScheduleRev 48 blockWords.reverse
  let finalSt := compressRounds sha256K schedule st
  { h0 := add32 st.h0 finalSt.h0,
    h1 := add32 st.h1 finalSt.h1,
    h2 := add32 st.h2 finalSt.h2,
    h3 := add32 st.h3 finalSt.h3,
    h4 := add32 st.h4 finalSt.h4,
    h5 := add32 st.h5 finalSt.h5,
    h6 := add32 st.h6 finalSt.h6,
    h7 := add32 st.h7 finalSt.h7 }

def mkZeroBytes : Nat → List Nat
  | 0 => []
  | n + 1 => 0 :: mkZeroBytes n

def uint64BigEndianBytes (v : Nat) : List Nat :=
  [ (v / (2 ^ 56)) % 256,
    (v / (2 ^ 48)) % 256,
    (v / (2 ^ 40)) % 256,
    (v / (2 ^ 32)) % 256,
    (v / (2 ^ 24)) % 256,
    (v / (2 ^ 16)) % 256,
    (v / (2 ^ 8)) % 256,
    v % 256 ]

def sha256Pad (msg : List Nat) : List Nat :=
  let len := msg.length
  let bitLen := len * 8
  let rem := (len + 1) % 64
  let padZeros := if rem ≤ 56 then 56 - rem else 120 - rem
  msg ++ (0x80 :: (mkZeroBytes padZeros ++ uint64BigEndianBytes bitLen))

/-- Structural parse of 4 big-endian bytes into one 32-bit word (`0` `Classical.choice`). -/
def takeWordsAux : Nat → List Nat → List Word32 × List Nat
  | 0, bs => ([], bs)
  | n + 1, bs =>
    match bs with
    | b0 :: bs1 =>
      match bs1 with
      | b1 :: bs2 =>
        match bs2 with
        | b2 :: bs3 =>
          match bs3 with
          | b3 :: rest =>
            let w := ((b0 % 256) * 16777216) + ((b1 % 256) * 65536) +
                     ((b2 % 256) * 256) + (b3 % 256)
            let (ws, tail) := takeWordsAux n rest
            (w :: ws, tail)
          | [] => ([], [])
        | [] => ([], [])
      | [] => ([], [])
    | [] => ([], [])

def compressBytesFuel : Nat → Digest256 → List Nat → Digest256
  | 0, st, _ => st
  | fuel + 1, st, bs =>
    match bs with
    | [] => st
    | _ :: _ =>
      let (blockWords, rest) := takeWordsAux 16 bs
      compressBytesFuel fuel (compressBlock st blockWords) rest

/-- Pure-`Init` FIPS 180-4 SHA-256 over a byte list (`0..255`). -/
def sha256Bytes (msg : List Nat) : Digest256 :=
  let padded := sha256Pad msg
  let numBlocks := padded.length / 64
  compressBytesFuel numBlocks sha256IV padded

def hexNibble (n : Nat) : Char :=
  match n % 16 with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

def word32ToHex (w : Word32) : String :=
  String.ofList
    [ hexNibble (w / 268435456),
      hexNibble (w / 16777216),
      hexNibble (w / 1048576),
      hexNibble (w / 65536),
      hexNibble (w / 4096),
      hexNibble (w / 256),
      hexNibble (w / 16),
      hexNibble w ]

def digestToHex (d : Digest256) : String :=
  word32ToHex d.h0 ++ word32ToHex d.h1 ++ word32ToHex d.h2 ++ word32ToHex d.h3 ++
  word32ToHex d.h4 ++ word32ToHex d.h5 ++ word32ToHex d.h6 ++ word32ToHex d.h7

/-! ### Zero-Axiom Kernel Trace Checker (Eliminates Call-by-Name Thunk Blowup) -/

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => exact Bool.noConfusion h

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => exact Bool.noConfusion h

def digestEq (a b : Digest256) : Bool :=
  Nat.beq a.h0 b.h0 && Nat.beq a.h1 b.h1 && Nat.beq a.h2 b.h2 && Nat.beq a.h3 b.h3 &&
  Nat.beq a.h4 b.h4 && Nat.beq a.h5 b.h5 && Nat.beq a.h6 b.h6 && Nat.beq a.h7 b.h7

private theorem digestEq_sound {a b : Digest256} (h : digestEq a b = true) : a = b := by
  cases a with
  | mk a0 a1 a2 a3 a4 a5 a6 a7 =>
    cases b with
    | mk b0 b1 b2 b3 b4 b5 b6 b7 =>
      have h0123456 :
          (Nat.beq a0 b0 && Nat.beq a1 b1 && Nat.beq a2 b2 && Nat.beq a3 b3 &&
           Nat.beq a4 b4 && Nat.beq a5 b5 && Nat.beq a6 b6) = true := bool_and_left h
      have h7 : a7 = b7 := Nat.eq_of_beq_eq_true (bool_and_right h)
      have h012345 := bool_and_left h0123456
      have h6 : a6 = b6 := Nat.eq_of_beq_eq_true (bool_and_right h0123456)
      have h01234 := bool_and_left h012345
      have h5 : a5 = b5 := Nat.eq_of_beq_eq_true (bool_and_right h012345)
      have h0123 := bool_and_left h01234
      have h4 : a4 = b4 := Nat.eq_of_beq_eq_true (bool_and_right h01234)
      have h012 := bool_and_left h0123
      have h3 : a3 = b3 := Nat.eq_of_beq_eq_true (bool_and_right h0123)
      have h01 := bool_and_left h012
      have h2 : a2 = b2 := Nat.eq_of_beq_eq_true (bool_and_right h012)
      have h0 : a0 = b0 := Nat.eq_of_beq_eq_true (bool_and_left h01)
      have h1 : a1 = b1 := Nat.eq_of_beq_eq_true (bool_and_right h01)
      rw [h0, h1, h2, h3, h4, h5, h6, h7]

def appendRev : List Word32 → List Word32 → List Word32
  | [], acc => acc.reverse
  | w :: ws, acc => appendRev ws (w :: acc)

def checkScheduleLoop (nextW : List Word32 → Word32) :
    Nat → List Word32 → List Word32 → Bool
  | 0, _, ws =>
    match ws with
    | [] => true
    | _ :: _ => false
  | rem + 1, acc, ws =>
    match ws with
    | [] => false
    | w :: ws' => Nat.beq (nextW acc) w && checkScheduleLoop nextW rem (w :: acc) ws'

def checkScheduleTrace : Nat → List Word32 → List Word32 → Bool :=
  checkScheduleLoop nextScheduleWord

def lastState (st : Digest256) : List Digest256 → Digest256
  | [] => st
  | s :: ss => lastState s ss

def checkRoundLoop (step : Word32 → Word32 → Digest256 → Digest256) :
    List Word32 → List Word32 → Digest256 → List Digest256 → Bool
  | [], ws, _, sts =>
    match ws with
    | [] =>
      match sts with
      | [] => true
      | _ :: _ => false
    | _ :: _ => false
  | k :: ks, ws, st, sts =>
    match ws with
    | [] => false
    | w :: ws' =>
      match sts with
      | [] => false
      | stNext :: sts' =>
        digestEq (step k w st) stNext && checkRoundLoop step ks ws' stNext sts'

def checkRoundTrace : List Word32 → List Word32 → Digest256 → List Digest256 → Bool :=
  checkRoundLoop compressRound

private theorem expandLoop_of_trace (nextW : List Word32 → Word32)
    (rem : Nat) (acc ws : List Word32)
    (h : checkScheduleLoop nextW rem acc ws = true) :
    expandLoop nextW rem acc = appendRev ws acc := by
  induction rem generalizing acc ws with
  | zero =>
    cases ws with
    | nil => rfl
    | cons _ _ => exact False.elim (Bool.noConfusion h)
  | succ rem ih =>
    cases ws with
    | nil => exact False.elim (Bool.noConfusion h)
    | cons w ws' =>
      have hw : nextW acc = w := Nat.eq_of_beq_eq_true (bool_and_left h)
      have htl : checkScheduleLoop nextW rem (w :: acc) ws' = true := bool_and_right h
      show expandLoop nextW rem (nextW acc :: acc) = appendRev ws' (w :: acc)
      rw [hw]
      exact ih (w :: acc) ws' htl

private theorem foldRounds_of_trace (step : Word32 → Word32 → Digest256 → Digest256)
    (ks ws : List Word32) (st : Digest256)
    (sts : List Digest256) (h : checkRoundLoop step ks ws st sts = true) :
    foldRounds step ks ws st = lastState st sts := by
  induction ks generalizing ws st sts with
  | nil =>
    cases ws with
    | nil =>
      cases sts with
      | nil => rfl
      | cons _ _ => exact False.elim (Bool.noConfusion h)
    | cons _ _ => exact False.elim (Bool.noConfusion h)
  | cons k ks ih =>
    cases ws with
    | nil => exact False.elim (Bool.noConfusion h)
    | cons w ws' =>
      cases sts with
      | nil => exact False.elim (Bool.noConfusion h)
      | cons stNext sts' =>
        have hstep : step k w st = stNext := digestEq_sound (bool_and_left h)
        have htl : checkRoundLoop step ks ws' stNext sts' = true := bool_and_right h
        show foldRounds step ks ws' (step k w st) = lastState stNext sts'
        rw [hstep]
        exact ih ws' stNext sts' htl

theorem compressBlock_of_trace (st : Digest256) (blockWords wsExt : List Word32)
    (sts : List Digest256)
    (hsched : checkScheduleTrace 48 blockWords.reverse wsExt = true)
    (hrounds : checkRoundTrace sha256K (appendRev wsExt blockWords.reverse) st sts = true) :
    compressBlock st blockWords =
      let finalSt := lastState st sts
      { h0 := add32 st.h0 finalSt.h0,
        h1 := add32 st.h1 finalSt.h1,
        h2 := add32 st.h2 finalSt.h2,
        h3 := add32 st.h3 finalSt.h3,
        h4 := add32 st.h4 finalSt.h4,
        h5 := add32 st.h5 finalSt.h5,
        h6 := add32 st.h6 finalSt.h6,
        h7 := add32 st.h7 finalSt.h7 } := by
  dsimp only [compressBlock, expandScheduleRev, compressRounds]
  rw [expandLoop_of_trace nextScheduleWord 48 blockWords.reverse wsExt hsched]
  rw [foldRounds_of_trace compressRound sha256K (appendRev wsExt blockWords.reverse) st sts hrounds]

private theorem sha256Bytes_one_block (msg : List Nat) (block0 : List Word32)
    (hlen : (sha256Pad msg).length / 64 = 1)
    (hcons : ∃ b bs, sha256Pad msg = b :: bs)
    (hblk : (takeWordsAux 16 (sha256Pad msg)).1 = block0) :
    sha256Bytes msg = compressBlock sha256IV block0 := by
  dsimp only [sha256Bytes]
  rw [hlen]
  match hcons with
  | ⟨b, bs, heq⟩ =>
    rw [heq] at hblk ⊢
    dsimp only [compressBytesFuel]
    rw [hblk]

private theorem mkZeroBytes_add (a b : Nat) :
    mkZeroBytes (a + b) = mkZeroBytes a ++ mkZeroBytes b := by
  induction a with
  | zero =>
    show mkZeroBytes (0 + b) = mkZeroBytes b
    rw [Nat.zero_add]
  | succ a ih =>
    have hsucc : (a + 1) + b = (a + b) + 1 := Nat.succ_add a b
    rw [hsucc]
    show 0 :: mkZeroBytes (a + b) = 0 :: (mkZeroBytes a ++ mkZeroBytes b)
    rw [ih]

private theorem takeWordsAux_append (n : Nat) (xs ys : List Nat)
    (hlen : xs.length = 4 * n) :
    takeWordsAux n (xs ++ ys) = ((takeWordsAux n xs).1, ys) := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons _ _ => exact False.elim (Nat.noConfusion hlen)
  | succ n ih =>
    cases xs with
    | nil => exact False.elim (Nat.noConfusion hlen)
    | cons b0 xs1 =>
      have hge4 : 4 ≤ 4 * (n + 1) := by
        rw [Nat.mul_succ 4 n]
        exact Nat.le_add_left 4 (4 * n)
      cases xs1 with
      | nil =>
        have h1 : 1 = 4 * (n + 1) := hlen
        rw [← h1] at hge4
        exact False.elim (Nat.not_lt_of_ge hge4 (by decide : 1 < 4))
      | cons b1 xs2 =>
        cases xs2 with
        | nil =>
          have h2 : 2 = 4 * (n + 1) := hlen
          rw [← h2] at hge4
          exact False.elim (Nat.not_lt_of_ge hge4 (by decide : 2 < 4))
        | cons b2 xs3 =>
          cases xs3 with
          | nil =>
            have h3 : 3 = 4 * (n + 1) := hlen
            rw [← h3] at hge4
            exact False.elim (Nat.not_lt_of_ge hge4 (by decide : 3 < 4))
          | cons b3 rest =>
            have hrest : rest.length = 4 * n := by
              have h4 : 4 * (n + 1) = 4 * n + 4 := Nat.mul_succ 4 n
              rw [h4] at hlen
              have hlen' : rest.length + 1 + 1 + 1 + 1 = 4 * n + 1 + 1 + 1 + 1 := hlen
              exact Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hlen')))
            show (let w := ((b0 % 256) * 16777216) + ((b1 % 256) * 65536) +
                           ((b2 % 256) * 256) + (b3 % 256)
                  let (ws, tail) := takeWordsAux n (rest ++ ys)
                  (w :: ws, tail)) =
                 (((let w := ((b0 % 256) * 16777216) + ((b1 % 256) * 65536) +
                             ((b2 % 256) * 256) + (b3 % 256)
                    let (ws, tail) := takeWordsAux n rest
                    (w :: ws, tail)).1), ys)
            rw [ih rest hrest]

private theorem sha256Bytes_two_blocks_split (msg p0 p1 : List Nat) (block0 block1 : List Word32)
    (hpad : sha256Pad msg = p0 ++ p1)
    (hp0len : p0.length = 64)
    (hp1len : p1.length = 64)
    (hcons0 : ∃ b0 bs0, p0 = b0 :: bs0)
    (hblk0 : (takeWordsAux 16 p0).1 = block0)
    (hcons1 : ∃ b1 bs1, p1 = b1 :: bs1)
    (hblk1 : (takeWordsAux 16 p1).1 = block1) :
    sha256Bytes msg = compressBlock (compressBlock sha256IV block0) block1 := by
  dsimp only [sha256Bytes]
  rw [hpad, List.length_append, hp0len, hp1len]
  have hdiv : (64 + 64) / 64 = 2 := rfl
  rw [hdiv]
  have htake0 : takeWordsAux 16 (p0 ++ p1) = (block0, p1) := by
    rw [takeWordsAux_append 16 p0 p1 hp0len, hblk0]
  match hcons0 with
  | ⟨b0, bs0, heq0⟩ =>
    rw [heq0] at htake0 ⊢
    dsimp only [List.cons_append] at htake0
    dsimp only [List.cons_append, compressBytesFuel]
    rw [htake0]
    match hcons1 with
    | ⟨b1, bs1, heq1⟩ =>
      rw [heq1] at hblk1 ⊢
      dsimp only [compressBytesFuel]
      rw [hblk1]

/-! ### NIST FIPS 180-4 Kernel-Verified Test Vectors (`[]` Zero-Axiom Proofs) -/

def nistEmptyDigest : Digest256 :=
  { h0 := 0xe3b0c442, h1 := 0x98fc1c14, h2 := 0x9afbf4c8, h3 := 0x996fb924,
    h4 := 0x27ae41e4, h5 := 0x649b934c, h6 := 0xa495991b, h7 := 0x7852b855 }

def nistAbcBytes : List Nat := [0x61, 0x62, 0x63]

def nistAbcDigest : Digest256 :=
  { h0 := 0xba7816bf, h1 := 0x8f01cfea, h2 := 0x414140de, h3 := 0x5dae2223,
    h4 := 0xb00361a3, h5 := 0x96177a9c, h6 := 0xb410ff61, h7 := 0xf20015ad }

/-- NIST FIPS 180-4 448-bit (2-block) test string `"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"`. -/
def nist448BitBytes : List Nat :=
  [ 0x61, 0x62, 0x63, 0x64, 0x62, 0x63, 0x64, 0x65,
    0x63, 0x64, 0x65, 0x66, 0x64, 0x65, 0x66, 0x67,
    0x65, 0x66, 0x67, 0x68, 0x66, 0x67, 0x68, 0x69,
    0x67, 0x68, 0x69, 0x6a, 0x68, 0x69, 0x6a, 0x6b,
    0x69, 0x6a, 0x6b, 0x6c, 0x6a, 0x6b, 0x6c, 0x6d,
    0x6b, 0x6c, 0x6d, 0x6e, 0x6c, 0x6d, 0x6e, 0x6f,
    0x6d, 0x6e, 0x6f, 0x70, 0x6e, 0x6f, 0x70, 0x71 ]

def nist448BitDigest : Digest256 :=
  { h0 := 0x248d6a61, h1 := 0xd20638b8, h2 := 0xe5c02693, h3 := 0x0c3e6039,
    h4 := 0xa33ce459, h5 := 0x64ff2167, h6 := 0xf6ecedd4, h7 := 0x19db06c1 }

-- nistEmpty verified: e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 (1 block(s))
private def nistEmptyWExt0 : List Word32 := [
  0x80000000, 0x00000000, 0x00205000, 0x00000000, 0x22000800, 0x00000000, 0x05089542, 0x80000000,
  0x58080000, 0x0040a000, 0x00162505, 0x66001800, 0xd6222580, 0x14225508, 0xd645f95c, 0xc9282000,
  0xc3f10094, 0x284ca766, 0x06886dc6, 0xa37bf116, 0x717cbe96, 0xfec2d74a, 0xa7b67f00, 0x811596a2,
  0x98a6e768, 0x03b20c82, 0x5d1da7c9, 0xb156b935, 0xc3ddca11, 0x249c107f, 0xc48d24ef, 0x5de54c30,
  0xdefece65, 0x2ca1480d, 0x3c15332c, 0x01cec9ad, 0x160cccd0, 0x0bacda98, 0x361b8fe0, 0xd2320ba6,
  0x029b7007, 0x7546587c, 0x07f54f39, 0xf808ddc3, 0xdcca7608, 0x5e427188, 0x44bcec5d, 0x3b5ec49b ]
private def nistEmptyStates0 : List Digest256 := [
  ⟨0x7c08884d, 0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0x18c7e2a2, 0x510e527f, 0x9b05688c, 0x1f83d9ab⟩,
  ⟨0x9ce564d0, 0x7c08884d, 0x6a09e667, 0xbb67ae85, 0x2001b256, 0x18c7e2a2, 0x510e527f, 0x9b05688c⟩,
  ⟨0xc4ac5526, 0x9ce564d0, 0x7c08884d, 0x6a09e667, 0x6fdb22fa, 0x2001b256, 0x18c7e2a2, 0x510e527f⟩,
  ⟨0x4c23eacb, 0xc4ac5526, 0x9ce564d0, 0x7c08884d, 0x3037e1b5, 0x6fdb22fa, 0x2001b256, 0x18c7e2a2⟩,
  ⟨0x4366f730, 0x4c23eacb, 0xc4ac5526, 0x9ce564d0, 0xe7d0641e, 0x3037e1b5, 0x6fdb22fa, 0x2001b256⟩,
  ⟨0x292e3b42, 0x4366f730, 0x4c23eacb, 0xc4ac5526, 0x4f6540fa, 0xe7d0641e, 0x3037e1b5, 0x6fdb22fa⟩,
  ⟨0xf0205590, 0x292e3b42, 0x4366f730, 0x4c23eacb, 0x82ede06f, 0x4f6540fa, 0xe7d0641e, 0x3037e1b5⟩,
  ⟨0x7ad5b1b6, 0xf0205590, 0x292e3b42, 0x4366f730, 0x53f94dcb, 0x82ede06f, 0x4f6540fa, 0xe7d0641e⟩,
  ⟨0xf52d63a5, 0x7ad5b1b6, 0xf0205590, 0x292e3b42, 0x7aafc618, 0x53f94dcb, 0x82ede06f, 0x4f6540fa⟩,
  ⟨0xefe8bf51, 0xf52d63a5, 0x7ad5b1b6, 0xf0205590, 0x53072289, 0x7aafc618, 0x53f94dcb, 0x82ede06f⟩,
  ⟨0x158bb921, 0xefe8bf51, 0xf52d63a5, 0x7ad5b1b6, 0xe23643ce, 0x53072289, 0x7aafc618, 0x53f94dcb⟩,
  ⟨0xf5434c40, 0x158bb921, 0xefe8bf51, 0xf52d63a5, 0xd7e07c92, 0xe23643ce, 0x53072289, 0x7aafc618⟩,
  ⟨0x2102d2cd, 0xf5434c40, 0x158bb921, 0xefe8bf51, 0xcdfdfe52, 0xd7e07c92, 0xe23643ce, 0x53072289⟩,
  ⟨0x45c013a7, 0x2102d2cd, 0xf5434c40, 0x158bb921, 0x2b427296, 0xcdfdfe52, 0xd7e07c92, 0xe23643ce⟩,
  ⟨0xb88afddb, 0x45c013a7, 0x2102d2cd, 0xf5434c40, 0x1ccfac39, 0x2b427296, 0xcdfdfe52, 0xd7e07c92⟩,
  ⟨0xb40085b5, 0xb88afddb, 0x45c013a7, 0x2102d2cd, 0x5cb8e863, 0x1ccfac39, 0x2b427296, 0xcdfdfe52⟩,
  ⟨0x470d554a, 0xb40085b5, 0xb88afddb, 0x45c013a7, 0x70d43aa7, 0x5cb8e863, 0x1ccfac39, 0x2b427296⟩,
  ⟨0xdd999a2b, 0x470d554a, 0xb40085b5, 0xb88afddb, 0x608c93d3, 0x70d43aa7, 0x5cb8e863, 0x1ccfac39⟩,
  ⟨0x3067996a, 0xdd999a2b, 0x470d554a, 0xb40085b5, 0xd398dcea, 0x608c93d3, 0x70d43aa7, 0x5cb8e863⟩,
  ⟨0x0a480908, 0x3067996a, 0xdd999a2b, 0x470d554a, 0x900d27ac, 0xd398dcea, 0x608c93d3, 0x70d43aa7⟩,
  ⟨0x75c7f0d8, 0x0a480908, 0x3067996a, 0xdd999a2b, 0x39953ccd, 0x900d27ac, 0xd398dcea, 0x608c93d3⟩,
  ⟨0x99a6cb19, 0x75c7f0d8, 0x0a480908, 0x3067996a, 0xc287981e, 0x39953ccd, 0x900d27ac, 0xd398dcea⟩,
  ⟨0x404d8054, 0x99a6cb19, 0x75c7f0d8, 0x0a480908, 0xb1653710, 0xc287981e, 0x39953ccd, 0x900d27ac⟩,
  ⟨0x985bed55, 0x404d8054, 0x99a6cb19, 0x75c7f0d8, 0x2c2c028d, 0xb1653710, 0xc287981e, 0x39953ccd⟩,
  ⟨0x7af6d48d, 0x985bed55, 0x404d8054, 0x99a6cb19, 0xf55f8c25, 0x2c2c028d, 0xb1653710, 0xc287981e⟩,
  ⟨0xc5b814ae, 0x7af6d48d, 0x985bed55, 0x404d8054, 0xe57ac3f4, 0xf55f8c25, 0x2c2c028d, 0xb1653710⟩,
  ⟨0x2c8b2ab9, 0xc5b814ae, 0x7af6d48d, 0x985bed55, 0x9f934283, 0xe57ac3f4, 0xf55f8c25, 0x2c2c028d⟩,
  ⟨0x6d8cc697, 0x2c8b2ab9, 0xc5b814ae, 0x7af6d48d, 0x66ed54fa, 0x9f934283, 0xe57ac3f4, 0xf55f8c25⟩,
  ⟨0x64bc9e1c, 0x6d8cc697, 0x2c8b2ab9, 0xc5b814ae, 0x95696b75, 0x66ed54fa, 0x9f934283, 0xe57ac3f4⟩,
  ⟨0x72d3a00d, 0x64bc9e1c, 0x6d8cc697, 0x2c8b2ab9, 0xb04ab22d, 0x95696b75, 0x66ed54fa, 0x9f934283⟩,
  ⟨0xa0bb0cdf, 0x72d3a00d, 0x64bc9e1c, 0x6d8cc697, 0x564a6626, 0xb04ab22d, 0x95696b75, 0x66ed54fa⟩,
  ⟨0x11e7025f, 0xa0bb0cdf, 0x72d3a00d, 0x64bc9e1c, 0xbbd7846c, 0x564a6626, 0xb04ab22d, 0x95696b75⟩,
  ⟨0xe390f3b6, 0x11e7025f, 0xa0bb0cdf, 0x72d3a00d, 0xccd25d8b, 0xbbd7846c, 0x564a6626, 0xb04ab22d⟩,
  ⟨0xa141b695, 0xe390f3b6, 0x11e7025f, 0xa0bb0cdf, 0x0bc457df, 0xccd25d8b, 0xbbd7846c, 0x564a6626⟩,
  ⟨0x44a181a7, 0xa141b695, 0xe390f3b6, 0x11e7025f, 0x6973aac2, 0x0bc457df, 0xccd25d8b, 0xbbd7846c⟩,
  ⟨0x641fe878, 0x44a181a7, 0xa141b695, 0xe390f3b6, 0x3a705ea9, 0x6973aac2, 0x0bc457df, 0xccd25d8b⟩,
  ⟨0xa096535d, 0x641fe878, 0x44a181a7, 0xa141b695, 0xfac06aed, 0x3a705ea9, 0x6973aac2, 0x0bc457df⟩,
  ⟨0x56e3dc4e, 0xa096535d, 0x641fe878, 0x44a181a7, 0xe807ea7f, 0xfac06aed, 0x3a705ea9, 0x6973aac2⟩,
  ⟨0x9e58e42f, 0x56e3dc4e, 0xa096535d, 0x641fe878, 0x85a71424, 0xe807ea7f, 0xfac06aed, 0x3a705ea9⟩,
  ⟨0x499911b1, 0x9e58e42f, 0x56e3dc4e, 0xa096535d, 0x716bb025, 0x85a71424, 0xe807ea7f, 0xfac06aed⟩,
  ⟨0xfe86c833, 0x499911b1, 0x9e58e42f, 0x56e3dc4e, 0x849879df, 0x716bb025, 0x85a71424, 0xe807ea7f⟩,
  ⟨0x2298f88e, 0xfe86c833, 0x499911b1, 0x9e58e42f, 0xf5c58ae9, 0x849879df, 0x716bb025, 0x85a71424⟩,
  ⟨0xdbb545ab, 0x2298f88e, 0xfe86c833, 0x499911b1, 0xe0403eb9, 0xf5c58ae9, 0x849879df, 0x716bb025⟩,
  ⟨0xe8e34752, 0xdbb545ab, 0x2298f88e, 0xfe86c833, 0x29426caa, 0xe0403eb9, 0xf5c58ae9, 0x849879df⟩,
  ⟨0xa40972d4, 0xe8e34752, 0xdbb545ab, 0x2298f88e, 0xaa2c1810, 0x29426caa, 0xe0403eb9, 0xf5c58ae9⟩,
  ⟨0x32fa442b, 0xa40972d4, 0xe8e34752, 0xdbb545ab, 0xd285c679, 0xaa2c1810, 0x29426caa, 0xe0403eb9⟩,
  ⟨0x54982d6c, 0x32fa442b, 0xa40972d4, 0xe8e34752, 0x8a6a82b2, 0xd285c679, 0xaa2c1810, 0x29426caa⟩,
  ⟨0x365a34cd, 0x54982d6c, 0x32fa442b, 0xa40972d4, 0xcbb3f8eb, 0x8a6a82b2, 0xd285c679, 0xaa2c1810⟩,
  ⟨0x62a82a5e, 0x365a34cd, 0x54982d6c, 0x32fa442b, 0x4cab6d8a, 0xcbb3f8eb, 0x8a6a82b2, 0xd285c679⟩,
  ⟨0x9798f5ed, 0x62a82a5e, 0x365a34cd, 0x54982d6c, 0xe90aa770, 0x4cab6d8a, 0xcbb3f8eb, 0x8a6a82b2⟩,
  ⟨0xc163cb21, 0x9798f5ed, 0x62a82a5e, 0x365a34cd, 0x36068bde, 0xe90aa770, 0x4cab6d8a, 0xcbb3f8eb⟩,
  ⟨0xd55e06c2, 0xc163cb21, 0x9798f5ed, 0x62a82a5e, 0xa194d14f, 0x36068bde, 0xe90aa770, 0x4cab6d8a⟩,
  ⟨0xb1b29c90, 0xd55e06c2, 0xc163cb21, 0x9798f5ed, 0x43a5def8, 0xa194d14f, 0x36068bde, 0xe90aa770⟩,
  ⟨0x3a0e9477, 0xb1b29c90, 0xd55e06c2, 0xc163cb21, 0xfd99936e, 0x43a5def8, 0xa194d14f, 0x36068bde⟩,
  ⟨0x2caf58ca, 0x3a0e9477, 0xb1b29c90, 0xd55e06c2, 0xe588e598, 0xfd99936e, 0x43a5def8, 0xa194d14f⟩,
  ⟨0x01638014, 0x2caf58ca, 0x3a0e9477, 0xb1b29c90, 0xadf94e0a, 0xe588e598, 0xfd99936e, 0x43a5def8⟩,
  ⟨0x7ec75212, 0x01638014, 0x2caf58ca, 0x3a0e9477, 0x7951a330, 0xadf94e0a, 0xe588e598, 0xfd99936e⟩,
  ⟨0xe7ec45bc, 0x7ec75212, 0x01638014, 0x2caf58ca, 0xe2a91edc, 0x7951a330, 0xadf94e0a, 0xe588e598⟩,
  ⟨0xe923abc6, 0xe7ec45bc, 0x7ec75212, 0x01638014, 0x08e0e6ea, 0xe2a91edc, 0x7951a330, 0xadf94e0a⟩,
  ⟨0x04441c0e, 0xe923abc6, 0xe7ec45bc, 0x7ec75212, 0xaaefa044, 0x08e0e6ea, 0xe2a91edc, 0x7951a330⟩,
  ⟨0xf41fc3ea, 0x04441c0e, 0xe923abc6, 0xe7ec45bc, 0x1c71eb3c, 0xaaefa044, 0x08e0e6ea, 0xe2a91edc⟩,
  ⟨0x5e8d0156, 0xf41fc3ea, 0x04441c0e, 0xe923abc6, 0x8511bf70, 0x1c71eb3c, 0xaaefa044, 0x08e0e6ea⟩,
  ⟨0xdd946d8f, 0x5e8d0156, 0xf41fc3ea, 0x04441c0e, 0xc9962ac0, 0x8511bf70, 0x1c71eb3c, 0xaaefa044⟩,
  ⟨0x79a6dddb, 0xdd946d8f, 0x5e8d0156, 0xf41fc3ea, 0xd69fef65, 0xc9962ac0, 0x8511bf70, 0x1c71eb3c⟩ ]
-- nistAbc verified: ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad (1 block(s))
private def nistAbcWExt0 : List Word32 := [
  0x61626380, 0x000f0000, 0x7da86405, 0x600003c6, 0x3e9d7b78, 0x0183fc00, 0x12dcbfdb, 0xe2e2c38e,
  0xc8215c1a, 0xb73679a2, 0xe5bc3909, 0x32663c5b, 0x9d209d67, 0xec8726cb, 0x702138a4, 0xd3b7973b,
  0x93f5997f, 0x3b68ba73, 0xaff4ffc1, 0xf10a5c62, 0x0a8b3996, 0x72af830a, 0x9409e33e, 0x24641522,
  0x9f47bf94, 0xf0a64f5a, 0x3e246a79, 0x27333ba3, 0x0c4763f2, 0x840abf27, 0x7a290d5d, 0x065c43da,
  0xfb3e89cb, 0xcc7617db, 0xb9e66c34, 0xa9993667, 0x84badedd, 0xc21462bc, 0x1487472c, 0xb20f7a99,
  0xef57b9cd, 0xebe6b238, 0x9fe3095e, 0x78bc8d4b, 0xa43fcf15, 0x668b2ff8, 0xeeaba2cc, 0x12b1edeb ]
private def nistAbcStates0 : List Digest256 := [
  ⟨0x5d6aebcd, 0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xfa2a4622, 0x510e527f, 0x9b05688c, 0x1f83d9ab⟩,
  ⟨0x5a6ad9ad, 0x5d6aebcd, 0x6a09e667, 0xbb67ae85, 0x78ce7989, 0xfa2a4622, 0x510e527f, 0x9b05688c⟩,
  ⟨0xc8c347a7, 0x5a6ad9ad, 0x5d6aebcd, 0x6a09e667, 0xf92939eb, 0x78ce7989, 0xfa2a4622, 0x510e527f⟩,
  ⟨0xd550f666, 0xc8c347a7, 0x5a6ad9ad, 0x5d6aebcd, 0x24e00850, 0xf92939eb, 0x78ce7989, 0xfa2a4622⟩,
  ⟨0x04409a6a, 0xd550f666, 0xc8c347a7, 0x5a6ad9ad, 0x43ada245, 0x24e00850, 0xf92939eb, 0x78ce7989⟩,
  ⟨0x2b4209f5, 0x04409a6a, 0xd550f666, 0xc8c347a7, 0x714260ad, 0x43ada245, 0x24e00850, 0xf92939eb⟩,
  ⟨0xe5030380, 0x2b4209f5, 0x04409a6a, 0xd550f666, 0x9b27a401, 0x714260ad, 0x43ada245, 0x24e00850⟩,
  ⟨0x85a07b5f, 0xe5030380, 0x2b4209f5, 0x04409a6a, 0x0c657a79, 0x9b27a401, 0x714260ad, 0x43ada245⟩,
  ⟨0x8e04ecb9, 0x85a07b5f, 0xe5030380, 0x2b4209f5, 0x32ca2d8c, 0x0c657a79, 0x9b27a401, 0x714260ad⟩,
  ⟨0x8c87346b, 0x8e04ecb9, 0x85a07b5f, 0xe5030380, 0x1cc92596, 0x32ca2d8c, 0x0c657a79, 0x9b27a401⟩,
  ⟨0x4798a3f4, 0x8c87346b, 0x8e04ecb9, 0x85a07b5f, 0x436b23e8, 0x1cc92596, 0x32ca2d8c, 0x0c657a79⟩,
  ⟨0xf71fc5a9, 0x4798a3f4, 0x8c87346b, 0x8e04ecb9, 0x816fd6e9, 0x436b23e8, 0x1cc92596, 0x32ca2d8c⟩,
  ⟨0x87912990, 0xf71fc5a9, 0x4798a3f4, 0x8c87346b, 0x1e578218, 0x816fd6e9, 0x436b23e8, 0x1cc92596⟩,
  ⟨0xd932eb16, 0x87912990, 0xf71fc5a9, 0x4798a3f4, 0x745a48de, 0x1e578218, 0x816fd6e9, 0x436b23e8⟩,
  ⟨0xc0645fde, 0xd932eb16, 0x87912990, 0xf71fc5a9, 0x0b92f20c, 0x745a48de, 0x1e578218, 0x816fd6e9⟩,
  ⟨0xb0fa238e, 0xc0645fde, 0xd932eb16, 0x87912990, 0x07590dcd, 0x0b92f20c, 0x745a48de, 0x1e578218⟩,
  ⟨0x21da9a9b, 0xb0fa238e, 0xc0645fde, 0xd932eb16, 0x8034229c, 0x07590dcd, 0x0b92f20c, 0x745a48de⟩,
  ⟨0xc2fbd9d1, 0x21da9a9b, 0xb0fa238e, 0xc0645fde, 0x846ee454, 0x8034229c, 0x07590dcd, 0x0b92f20c⟩,
  ⟨0xfe777bbf, 0xc2fbd9d1, 0x21da9a9b, 0xb0fa238e, 0xcc899961, 0x846ee454, 0x8034229c, 0x07590dcd⟩,
  ⟨0xe1f20c33, 0xfe777bbf, 0xc2fbd9d1, 0x21da9a9b, 0xb0638179, 0xcc899961, 0x846ee454, 0x8034229c⟩,
  ⟨0x9dc68b63, 0xe1f20c33, 0xfe777bbf, 0xc2fbd9d1, 0x8ada8930, 0xb0638179, 0xcc899961, 0x846ee454⟩,
  ⟨0xc2606d6d, 0x9dc68b63, 0xe1f20c33, 0xfe777bbf, 0xe1257970, 0x8ada8930, 0xb0638179, 0xcc899961⟩,
  ⟨0xa7a3623f, 0xc2606d6d, 0x9dc68b63, 0xe1f20c33, 0x49f5114a, 0xe1257970, 0x8ada8930, 0xb0638179⟩,
  ⟨0xc5d53d8d, 0xa7a3623f, 0xc2606d6d, 0x9dc68b63, 0xaa47c347, 0x49f5114a, 0xe1257970, 0x8ada8930⟩,
  ⟨0x1c2c2838, 0xc5d53d8d, 0xa7a3623f, 0xc2606d6d, 0x2823ef91, 0xaa47c347, 0x49f5114a, 0xe1257970⟩,
  ⟨0xcde8037d, 0x1c2c2838, 0xc5d53d8d, 0xa7a3623f, 0x14383d8e, 0x2823ef91, 0xaa47c347, 0x49f5114a⟩,
  ⟨0xb62ec4bc, 0xcde8037d, 0x1c2c2838, 0xc5d53d8d, 0xc74c6516, 0x14383d8e, 0x2823ef91, 0xaa47c347⟩,
  ⟨0x77d37528, 0xb62ec4bc, 0xcde8037d, 0x1c2c2838, 0xedffbff8, 0xc74c6516, 0x14383d8e, 0x2823ef91⟩,
  ⟨0x363482c9, 0x77d37528, 0xb62ec4bc, 0xcde8037d, 0x6112a3b7, 0xedffbff8, 0xc74c6516, 0x14383d8e⟩,
  ⟨0xa0060b30, 0x363482c9, 0x77d37528, 0xb62ec4bc, 0xade79437, 0x6112a3b7, 0xedffbff8, 0xc74c6516⟩,
  ⟨0xea992a22, 0xa0060b30, 0x363482c9, 0x77d37528, 0x0109ab3a, 0xade79437, 0x6112a3b7, 0xedffbff8⟩,
  ⟨0x73b33bf5, 0xea992a22, 0xa0060b30, 0x363482c9, 0xba591112, 0x0109ab3a, 0xade79437, 0x6112a3b7⟩,
  ⟨0x98e12507, 0x73b33bf5, 0xea992a22, 0xa0060b30, 0x9cd9f5f6, 0xba591112, 0x0109ab3a, 0xade79437⟩,
  ⟨0xfe604df5, 0x98e12507, 0x73b33bf5, 0xea992a22, 0x59249dd3, 0x9cd9f5f6, 0xba591112, 0x0109ab3a⟩,
  ⟨0xa9a7738c, 0xfe604df5, 0x98e12507, 0x73b33bf5, 0x085f3833, 0x59249dd3, 0x9cd9f5f6, 0xba591112⟩,
  ⟨0x65a0cfe4, 0xa9a7738c, 0xfe604df5, 0x98e12507, 0xf4b002d6, 0x085f3833, 0x59249dd3, 0x9cd9f5f6⟩,
  ⟨0x41a65cb1, 0x65a0cfe4, 0xa9a7738c, 0xfe604df5, 0x0772a26b, 0xf4b002d6, 0x085f3833, 0x59249dd3⟩,
  ⟨0x34df1604, 0x41a65cb1, 0x65a0cfe4, 0xa9a7738c, 0xa507a53d, 0x0772a26b, 0xf4b002d6, 0x085f3833⟩,
  ⟨0x6dc57a8a, 0x34df1604, 0x41a65cb1, 0x65a0cfe4, 0xf0781bc8, 0xa507a53d, 0x0772a26b, 0xf4b002d6⟩,
  ⟨0x79ea687a, 0x6dc57a8a, 0x34df1604, 0x41a65cb1, 0x1efbc0a0, 0xf0781bc8, 0xa507a53d, 0x0772a26b⟩,
  ⟨0xd6670766, 0x79ea687a, 0x6dc57a8a, 0x34df1604, 0x26352d63, 0x1efbc0a0, 0xf0781bc8, 0xa507a53d⟩,
  ⟨0xdf46652f, 0xd6670766, 0x79ea687a, 0x6dc57a8a, 0x838b2711, 0x26352d63, 0x1efbc0a0, 0xf0781bc8⟩,
  ⟨0x17aa0dfe, 0xdf46652f, 0xd6670766, 0x79ea687a, 0xdecd4715, 0x838b2711, 0x26352d63, 0x1efbc0a0⟩,
  ⟨0x9d4baf93, 0x17aa0dfe, 0xdf46652f, 0xd6670766, 0xfda24c2e, 0xdecd4715, 0x838b2711, 0x26352d63⟩,
  ⟨0x26628815, 0x9d4baf93, 0x17aa0dfe, 0xdf46652f, 0xa80f11f0, 0xfda24c2e, 0xdecd4715, 0x838b2711⟩,
  ⟨0x72ab4b91, 0x26628815, 0x9d4baf93, 0x17aa0dfe, 0xb7755da1, 0xa80f11f0, 0xfda24c2e, 0xdecd4715⟩,
  ⟨0xa14c14b0, 0x72ab4b91, 0x26628815, 0x9d4baf93, 0xd57b94a9, 0xb7755da1, 0xa80f11f0, 0xfda24c2e⟩,
  ⟨0x4172328d, 0xa14c14b0, 0x72ab4b91, 0x26628815, 0xfecf0bc6, 0xd57b94a9, 0xb7755da1, 0xa80f11f0⟩,
  ⟨0x05757ceb, 0x4172328d, 0xa14c14b0, 0x72ab4b91, 0xbd714038, 0xfecf0bc6, 0xd57b94a9, 0xb7755da1⟩,
  ⟨0xf11bfaa8, 0x05757ceb, 0x4172328d, 0xa14c14b0, 0x6e5c390c, 0xbd714038, 0xfecf0bc6, 0xd57b94a9⟩,
  ⟨0x7a0508a1, 0xf11bfaa8, 0x05757ceb, 0x4172328d, 0x52f1ccf7, 0x6e5c390c, 0xbd714038, 0xfecf0bc6⟩,
  ⟨0x886e7a22, 0x7a0508a1, 0xf11bfaa8, 0x05757ceb, 0x49231c1e, 0x52f1ccf7, 0x6e5c390c, 0xbd714038⟩,
  ⟨0x101fd28f, 0x886e7a22, 0x7a0508a1, 0xf11bfaa8, 0x529e7d00, 0x49231c1e, 0x52f1ccf7, 0x6e5c390c⟩,
  ⟨0xf5702fdb, 0x101fd28f, 0x886e7a22, 0x7a0508a1, 0x9f4787c3, 0x529e7d00, 0x49231c1e, 0x52f1ccf7⟩,
  ⟨0x3ec45cdb, 0xf5702fdb, 0x101fd28f, 0x886e7a22, 0xe50e1b4f, 0x9f4787c3, 0x529e7d00, 0x49231c1e⟩,
  ⟨0x38cc9913, 0x3ec45cdb, 0xf5702fdb, 0x101fd28f, 0x54cb266b, 0xe50e1b4f, 0x9f4787c3, 0x529e7d00⟩,
  ⟨0xfcd1887b, 0x38cc9913, 0x3ec45cdb, 0xf5702fdb, 0x9b5e906c, 0x54cb266b, 0xe50e1b4f, 0x9f4787c3⟩,
  ⟨0xc062d46f, 0xfcd1887b, 0x38cc9913, 0x3ec45cdb, 0x7e44008e, 0x9b5e906c, 0x54cb266b, 0xe50e1b4f⟩,
  ⟨0xffb70472, 0xc062d46f, 0xfcd1887b, 0x38cc9913, 0x6d83bfc6, 0x7e44008e, 0x9b5e906c, 0x54cb266b⟩,
  ⟨0xb6ae8fff, 0xffb70472, 0xc062d46f, 0xfcd1887b, 0xb21bad3d, 0x6d83bfc6, 0x7e44008e, 0x9b5e906c⟩,
  ⟨0xb85e2ce9, 0xb6ae8fff, 0xffb70472, 0xc062d46f, 0x961f4894, 0xb21bad3d, 0x6d83bfc6, 0x7e44008e⟩,
  ⟨0x04d24d6c, 0xb85e2ce9, 0xb6ae8fff, 0xffb70472, 0x948d25b6, 0x961f4894, 0xb21bad3d, 0x6d83bfc6⟩,
  ⟨0xd39a2165, 0x04d24d6c, 0xb85e2ce9, 0xb6ae8fff, 0xfb121210, 0x948d25b6, 0x961f4894, 0xb21bad3d⟩,
  ⟨0x506e3058, 0xd39a2165, 0x04d24d6c, 0xb85e2ce9, 0x5ef50f24, 0xfb121210, 0x948d25b6, 0x961f4894⟩ ]
-- nist448 verified: 248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1 (2 block(s))
private def nist448WExt0 : List Word32 := [
  0xeb8012ad, 0xa7c3ae92, 0x76e93ba2, 0xba42e743, 0x92a92204, 0xd847e75e, 0x9e160036, 0xb280a7cb,
  0xddeb1516, 0xf36586f4, 0x969cd048, 0xe959d99d, 0x6accc0ec, 0xf54cb098, 0x2af1b2da, 0xee59c4c9,
  0xa835e16a, 0x1dff4429, 0xd6e15959, 0xc397cd6e, 0x6f1801ca, 0x21574205, 0x35ff7a84, 0x9743ee78,
  0xe44183e7, 0x0d09f00d, 0x9c89af54, 0x042d5bef, 0x71f134d0, 0x0f94f463, 0x7e49dc63, 0x6f65c997,
  0x0b706583, 0x179312ca, 0x503054e9, 0xba125c39, 0x7e9392c9, 0xd5cbaa1e, 0x78e0585d, 0xf6e7611c,
  0x8ac830ce, 0x8b47a303, 0xfd6e627f, 0x8c6e2c6a, 0x4001adf1, 0x1a3dd097, 0xa9df6f62, 0x6aa60a39 ]
private def nist448States0 : List Digest256 := [
  ⟨0x5d6aebb1, 0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xfa2a4606, 0x510e527f, 0x9b05688c, 0x1f83d9ab⟩,
  ⟨0x2f2d5fcf, 0x5d6aebb1, 0x6a09e667, 0xbb67ae85, 0x4eb1cfce, 0xfa2a4606, 0x510e527f, 0x9b05688c⟩,
  ⟨0x97651825, 0x2f2d5fcf, 0x5d6aebb1, 0x6a09e667, 0x62d5c49e, 0x4eb1cfce, 0xfa2a4606, 0x510e527f⟩,
  ⟨0x4a8d64d5, 0x97651825, 0x2f2d5fcf, 0x5d6aebb1, 0x6494841b, 0x62d5c49e, 0x4eb1cfce, 0xfa2a4606⟩,
  ⟨0xf921c212, 0x4a8d64d5, 0x97651825, 0x2f2d5fcf, 0x05c4f88a, 0x6494841b, 0x62d5c49e, 0x4eb1cfce⟩,
  ⟨0x55c8ef48, 0xf921c212, 0x4a8d64d5, 0x97651825, 0x7ff91c94, 0x05c4f88a, 0x6494841b, 0x62d5c49e⟩,
  ⟨0x485835b7, 0x55c8ef48, 0xf921c212, 0x4a8d64d5, 0x39a5b2ca, 0x7ff91c94, 0x05c4f88a, 0x6494841b⟩,
  ⟨0xd237e6db, 0x485835b7, 0x55c8ef48, 0xf921c212, 0xa401d211, 0x39a5b2ca, 0x7ff91c94, 0x05c4f88a⟩,
  ⟨0x359f2bce, 0xd237e6db, 0x485835b7, 0x55c8ef48, 0xc09ffec4, 0xa401d211, 0x39a5b2ca, 0x7ff91c94⟩,
  ⟨0x3a474b2b, 0x359f2bce, 0xd237e6db, 0x485835b7, 0x9037b3b8, 0xc09ffec4, 0xa401d211, 0x39a5b2ca⟩,
  ⟨0xb8e2b4cb, 0x3a474b2b, 0x359f2bce, 0xd237e6db, 0x443ed29e, 0x9037b3b8, 0xc09ffec4, 0xa401d211⟩,
  ⟨0x1762215c, 0xb8e2b4cb, 0x3a474b2b, 0x359f2bce, 0xee1c97a8, 0x443ed29e, 0x9037b3b8, 0xc09ffec4⟩,
  ⟨0x101a4861, 0x1762215c, 0xb8e2b4cb, 0x3a474b2b, 0x839a0fc9, 0xee1c97a8, 0x443ed29e, 0x9037b3b8⟩,
  ⟨0xd68e6457, 0x101a4861, 0x1762215c, 0xb8e2b4cb, 0x9243f8af, 0x839a0fc9, 0xee1c97a8, 0x443ed29e⟩,
  ⟨0xdd16cbb3, 0xd68e6457, 0x101a4861, 0x1762215c, 0x9162aded, 0x9243f8af, 0x839a0fc9, 0xee1c97a8⟩,
  ⟨0xc3486194, 0xdd16cbb3, 0xd68e6457, 0x101a4861, 0x1496a54f, 0x9162aded, 0x9243f8af, 0x839a0fc9⟩,
  ⟨0xb9dcacb1, 0xc3486194, 0xdd16cbb3, 0xd68e6457, 0xd4f64250, 0x1496a54f, 0x9162aded, 0x9243f8af⟩,
  ⟨0x046a193e, 0xb9dcacb1, 0xc3486194, 0xdd16cbb3, 0x885370b6, 0xd4f64250, 0x1496a54f, 0x9162aded⟩,
  ⟨0xf402f058, 0x046a193e, 0xb9dcacb1, 0xc3486194, 0x6f433549, 0x885370b6, 0xd4f64250, 0x1496a54f⟩,
  ⟨0x2139187b, 0xf402f058, 0x046a193e, 0xb9dcacb1, 0x7c304206, 0x6f433549, 0x885370b6, 0xd4f64250⟩,
  ⟨0xd70ac17d, 0x2139187b, 0xf402f058, 0x046a193e, 0x7cc6b262, 0x7c304206, 0x6f433549, 0x885370b6⟩,
  ⟨0x1b2b66b8, 0xd70ac17d, 0x2139187b, 0xf402f058, 0xd560b028, 0x7cc6b262, 0x7c304206, 0x6f433549⟩,
  ⟨0xae2e2d4f, 0x1b2b66b8, 0xd70ac17d, 0x2139187b, 0xf074fc95, 0xd560b028, 0x7cc6b262, 0x7c304206⟩,
  ⟨0x59fce6b9, 0xae2e2d4f, 0x1b2b66b8, 0xd70ac17d, 0xa2c7d51d, 0xf074fc95, 0xd560b028, 0x7cc6b262⟩,
  ⟨0x4a885065, 0x59fce6b9, 0xae2e2d4f, 0x1b2b66b8, 0x763597fb, 0xa2c7d51d, 0xf074fc95, 0xd560b028⟩,
  ⟨0x573221da, 0x4a885065, 0x59fce6b9, 0xae2e2d4f, 0x36e74eb4, 0x763597fb, 0xa2c7d51d, 0xf074fc95⟩,
  ⟨0x128661da, 0x573221da, 0x4a885065, 0x59fce6b9, 0x1162d575, 0x36e74eb4, 0x763597fb, 0xa2c7d51d⟩,
  ⟨0x73f858af, 0x128661da, 0x573221da, 0x4a885065, 0xe77c797f, 0x1162d575, 0x36e74eb4, 0x763597fb⟩,
  ⟨0x74bcf468, 0x73f858af, 0x128661da, 0x573221da, 0x72abaecd, 0xe77c797f, 0x1162d575, 0x36e74eb4⟩,
  ⟨0xdf7151a0, 0x74bcf468, 0x73f858af, 0x128661da, 0x7629c961, 0x72abaecd, 0xe77c797f, 0x1162d575⟩,
  ⟨0xeb43f3ed, 0xdf7151a0, 0x74bcf468, 0x73f858af, 0x0635d880, 0x7629c961, 0x72abaecd, 0xe77c797f⟩,
  ⟨0x5581ab07, 0xeb43f3ed, 0xdf7151a0, 0x74bcf468, 0xdf980085, 0x0635d880, 0x7629c961, 0x72abaecd⟩,
  ⟨0x9fc905c8, 0x5581ab07, 0xeb43f3ed, 0xdf7151a0, 0xa94d2af1, 0xdf980085, 0x0635d880, 0x7629c961⟩,
  ⟨0x9ce5a62f, 0x9fc905c8, 0x5581ab07, 0xeb43f3ed, 0x6ef3b6bd, 0xa94d2af1, 0xdf980085, 0x0635d880⟩,
  ⟨0x1df8e885, 0x9ce5a62f, 0x9fc905c8, 0x5581ab07, 0x2a9e048e, 0x6ef3b6bd, 0xa94d2af1, 0xdf980085⟩,
  ⟨0x0786dce8, 0x1df8e885, 0x9ce5a62f, 0x9fc905c8, 0xde2a21d1, 0x2a9e048e, 0x6ef3b6bd, 0xa94d2af1⟩,
  ⟨0x2c55d3a6, 0x0786dce8, 0x1df8e885, 0x9ce5a62f, 0xb067c1af, 0xde2a21d1, 0x2a9e048e, 0x6ef3b6bd⟩,
  ⟨0xa985b4be, 0x2c55d3a6, 0x0786dce8, 0x1df8e885, 0xf72bf353, 0xb067c1af, 0xde2a21d1, 0x2a9e048e⟩,
  ⟨0x91ac9d5d, 0xa985b4be, 0x2c55d3a6, 0x0786dce8, 0x68d8d590, 0xf72bf353, 0xb067c1af, 0xde2a21d1⟩,
  ⟨0x7e4d30b8, 0x91ac9d5d, 0xa985b4be, 0x2c55d3a6, 0x9f5b9b6d, 0x68d8d590, 0xf72bf353, 0xb067c1af⟩,
  ⟨0x7e056794, 0x7e4d30b8, 0x91ac9d5d, 0xa985b4be, 0x423b26c0, 0x9f5b9b6d, 0x68d8d590, 0xf72bf353⟩,
  ⟨0x508a16ab, 0x7e056794, 0x7e4d30b8, 0x91ac9d5d, 0x45459d97, 0x423b26c0, 0x9f5b9b6d, 0x68d8d590⟩,
  ⟨0xb62c7013, 0x508a16ab, 0x7e056794, 0x7e4d30b8, 0x80a92a00, 0x45459d97, 0x423b26c0, 0x9f5b9b6d⟩,
  ⟨0x167361de, 0xb62c7013, 0x508a16ab, 0x7e056794, 0x41dd3844, 0x80a92a00, 0x45459d97, 0x423b26c0⟩,
  ⟨0xde71e2f2, 0x167361de, 0xb62c7013, 0x508a16ab, 0xff61c636, 0x41dd3844, 0x80a92a00, 0x45459d97⟩,
  ⟨0x18f0d19d, 0xde71e2f2, 0x167361de, 0xb62c7013, 0x6b88472c, 0xff61c636, 0x41dd3844, 0x80a92a00⟩,
  ⟨0x165be9cd, 0x18f0d19d, 0xde71e2f2, 0x167361de, 0xa483f080, 0x6b88472c, 0xff61c636, 0x41dd3844⟩,
  ⟨0x13d82741, 0x165be9cd, 0x18f0d19d, 0xde71e2f2, 0xa7802a4d, 0xa483f080, 0x6b88472c, 0xff61c636⟩,
  ⟨0x017b9d99, 0x13d82741, 0x165be9cd, 0x18f0d19d, 0xaeb10b60, 0xa7802a4d, 0xa483f080, 0x6b88472c⟩,
  ⟨0x543c99a1, 0x017b9d99, 0x13d82741, 0x165be9cd, 0x16f134b6, 0xaeb10b60, 0xa7802a4d, 0xa483f080⟩,
  ⟨0x758ca97a, 0x543c99a1, 0x017b9d99, 0x13d82741, 0x100cf2ea, 0x16f134b6, 0xaeb10b60, 0xa7802a4d⟩,
  ⟨0x81c1cde0, 0x758ca97a, 0x543c99a1, 0x017b9d99, 0x5c47eb7b, 0x100cf2ea, 0x16f134b6, 0xaeb10b60⟩,
  ⟨0xb8d55619, 0x81c1cde0, 0x758ca97a, 0x543c99a1, 0x1c806a61, 0x5c47eb7b, 0x100cf2ea, 0x16f134b6⟩,
  ⟨0x1d6de87a, 0xb8d55619, 0x81c1cde0, 0x758ca97a, 0x3443bed4, 0x1c806a61, 0x5c47eb7b, 0x100cf2ea⟩,
  ⟨0xf907b313, 0x1d6de87a, 0xb8d55619, 0x81c1cde0, 0x61a41711, 0x3443bed4, 0x1c806a61, 0x5c47eb7b⟩,
  ⟨0x9e57c4a0, 0xf907b313, 0x1d6de87a, 0xb8d55619, 0xeec13548, 0x61a41711, 0x3443bed4, 0x1c806a61⟩,
  ⟨0x71629856, 0x9e57c4a0, 0xf907b313, 0x1d6de87a, 0x2f6c8c4e, 0xeec13548, 0x61a41711, 0x3443bed4⟩,
  ⟨0x7c015a2c, 0x71629856, 0x9e57c4a0, 0xf907b313, 0xcb9d3dd0, 0x2f6c8c4e, 0xeec13548, 0x61a41711⟩,
  ⟨0x921fccb6, 0x7c015a2c, 0x71629856, 0x9e57c4a0, 0x43d8a034, 0xcb9d3dd0, 0x2f6c8c4e, 0xeec13548⟩,
  ⟨0xe18f259a, 0x921fccb6, 0x7c015a2c, 0x71629856, 0x51e15869, 0x43d8a034, 0xcb9d3dd0, 0x2f6c8c4e⟩,
  ⟨0xbcfce922, 0xe18f259a, 0x921fccb6, 0x7c015a2c, 0x962d8621, 0x51e15869, 0x43d8a034, 0xcb9d3dd0⟩,
  ⟨0xf6f443f8, 0xbcfce922, 0xe18f259a, 0x921fccb6, 0xacc75916, 0x962d8621, 0x51e15869, 0x43d8a034⟩,
  ⟨0x86126910, 0xf6f443f8, 0xbcfce922, 0xe18f259a, 0x2fc08f85, 0xacc75916, 0x962d8621, 0x51e15869⟩,
  ⟨0x1bdc6f6f, 0x86126910, 0xf6f443f8, 0xbcfce922, 0x25d2430a, 0x2fc08f85, 0xacc75916, 0x962d8621⟩ ]
private def nist448Mid0 : Digest256 := ⟨0x85e655d6, 0x417a1795, 0x3363376a, 0x624cde5c, 0x76e09589, 0xcac5f811, 0xcc4b32c1, 0xf20e533a⟩
private def nist448WExt1 : List Word32 := [
  0x00000000, 0x00d80000, 0x00000000, 0x00003677, 0x00000000, 0x1df5600d, 0x000001c0, 0x1c00501c,
  0x01b00000, 0x220a8d94, 0x0000a365, 0x177017e7, 0x63d38035, 0x090ab713, 0x4c7539ca, 0x0f19a8c9,
  0x5df4b0c4, 0xe257036a, 0xc97bb6f1, 0xc5b46f4d, 0xf8253c4e, 0xa558d189, 0x78696285, 0xed07117f,
  0x107358f6, 0x390ae496, 0x565010a2, 0xc51d7d44, 0x9e74c972, 0x6614b561, 0x30fc129d, 0x9ac684a8,
  0x2b658dbd, 0xe290f793, 0x9eebb24c, 0x9713b5de, 0x41061ab7, 0xe022e23b, 0x0772079e, 0x7de22d9c,
  0xc8b83778, 0x75a79849, 0xd93dbddb, 0x0a036c9d, 0xcb4f6ac6, 0x823f97e2, 0xea2f2a7a, 0xb9018b52 ]
private def nist448States1 : List Digest256 := [
  ⟨0x7c20c838, 0x85e655d6, 0x417a1795, 0x3363376a, 0x4670ae6e, 0x76e09589, 0xcac5f811, 0xcc4b32c1⟩,
  ⟨0x7c3c0f86, 0x7c20c838, 0x85e655d6, 0x417a1795, 0x8c51be64, 0x4670ae6e, 0x76e09589, 0xcac5f811⟩,
  ⟨0xfd1eebdc, 0x7c3c0f86, 0x7c20c838, 0x85e655d6, 0xaf71b9ea, 0x8c51be64, 0x4670ae6e, 0x76e09589⟩,
  ⟨0xf268faa9, 0xfd1eebdc, 0x7c3c0f86, 0x7c20c838, 0xe20362ef, 0xaf71b9ea, 0x8c51be64, 0x4670ae6e⟩,
  ⟨0x185a5d79, 0xf268faa9, 0xfd1eebdc, 0x7c3c0f86, 0x8dff3001, 0xe20362ef, 0xaf71b9ea, 0x8c51be64⟩,
  ⟨0x3eeb6c06, 0x185a5d79, 0xf268faa9, 0xfd1eebdc, 0xfe20cda6, 0x8dff3001, 0xe20362ef, 0xaf71b9ea⟩,
  ⟨0x89bba3f1, 0x3eeb6c06, 0x185a5d79, 0xf268faa9, 0x0a34df03, 0xfe20cda6, 0x8dff3001, 0xe20362ef⟩,
  ⟨0xbf9a93a0, 0x89bba3f1, 0x3eeb6c06, 0x185a5d79, 0x059abdd1, 0x0a34df03, 0xfe20cda6, 0x8dff3001⟩,
  ⟨0x2c096744, 0xbf9a93a0, 0x89bba3f1, 0x3eeb6c06, 0xabfa465b, 0x059abdd1, 0x0a34df03, 0xfe20cda6⟩,
  ⟨0x2d964e86, 0x2c096744, 0xbf9a93a0, 0x89bba3f1, 0xaa27ed82, 0xabfa465b, 0x059abdd1, 0x0a34df03⟩,
  ⟨0x5b35025b, 0x2d964e86, 0x2c096744, 0xbf9a93a0, 0x10e77723, 0xaa27ed82, 0xabfa465b, 0x059abdd1⟩,
  ⟨0x5eb4ec40, 0x5b35025b, 0x2d964e86, 0x2c096744, 0xe11b4548, 0x10e77723, 0xaa27ed82, 0xabfa465b⟩,
  ⟨0x35ee996d, 0x5eb4ec40, 0x5b35025b, 0x2d964e86, 0x5c24e2a2, 0xe11b4548, 0x10e77723, 0xaa27ed82⟩,
  ⟨0xd74080fa, 0x35ee996d, 0x5eb4ec40, 0x5b35025b, 0x68aa893f, 0x5c24e2a2, 0xe11b4548, 0x10e77723⟩,
  ⟨0x0cea5cbc, 0xd74080fa, 0x35ee996d, 0x5eb4ec40, 0x60356548, 0x68aa893f, 0x5c24e2a2, 0xe11b4548⟩,
  ⟨0x16a8cc79, 0x0cea5cbc, 0xd74080fa, 0x35ee996d, 0x0fcb1f6f, 0x60356548, 0x68aa893f, 0x5c24e2a2⟩,
  ⟨0xf16f634e, 0x16a8cc79, 0x0cea5cbc, 0xd74080fa, 0x8b21cdc1, 0x0fcb1f6f, 0x60356548, 0x68aa893f⟩,
  ⟨0x23dcb6c2, 0xf16f634e, 0x16a8cc79, 0x0cea5cbc, 0xca9182d3, 0x8b21cdc1, 0x0fcb1f6f, 0x60356548⟩,
  ⟨0xdcff40fd, 0x23dcb6c2, 0xf16f634e, 0x16a8cc79, 0x69bf7b95, 0xca9182d3, 0x8b21cdc1, 0x0fcb1f6f⟩,
  ⟨0x76f1a2bc, 0xdcff40fd, 0x23dcb6c2, 0xf16f634e, 0x0dc84bb1, 0x69bf7b95, 0xca9182d3, 0x8b21cdc1⟩,
  ⟨0x20aad899, 0x76f1a2bc, 0xdcff40fd, 0x23dcb6c2, 0xcc4769f2, 0x0dc84bb1, 0x69bf7b95, 0xca9182d3⟩,
  ⟨0xd44dc81a, 0x20aad899, 0x76f1a2bc, 0xdcff40fd, 0x5bace62d, 0xcc4769f2, 0x0dc84bb1, 0x69bf7b95⟩,
  ⟨0xf13ae55b, 0xd44dc81a, 0x20aad899, 0x76f1a2bc, 0x966aa287, 0x5bace62d, 0xcc4769f2, 0x0dc84bb1⟩,
  ⟨0xa4195b91, 0xf13ae55b, 0xd44dc81a, 0x20aad899, 0xeddbd6ed, 0x966aa287, 0x5bace62d, 0xcc4769f2⟩,
  ⟨0x4984fa79, 0xa4195b91, 0xf13ae55b, 0xd44dc81a, 0xa530d939, 0xeddbd6ed, 0x966aa287, 0x5bace62d⟩,
  ⟨0xaa6cb982, 0x4984fa79, 0xa4195b91, 0xf13ae55b, 0x0b5eeea4, 0xa530d939, 0xeddbd6ed, 0x966aa287⟩,
  ⟨0x9450fbbc, 0xaa6cb982, 0x4984fa79, 0xa4195b91, 0x09166dda, 0x0b5eeea4, 0xa530d939, 0xeddbd6ed⟩,
  ⟨0x0d936bab, 0x9450fbbc, 0xaa6cb982, 0x4984fa79, 0x6e495d4b, 0x09166dda, 0x0b5eeea4, 0xa530d939⟩,
  ⟨0xd958b529, 0x0d936bab, 0x9450fbbc, 0xaa6cb982, 0xc2fa99b1, 0x6e495d4b, 0x09166dda, 0x0b5eeea4⟩,
  ⟨0x1cfa5eb0, 0xd958b529, 0x0d936bab, 0x9450fbbc, 0x6c49db9f, 0xc2fa99b1, 0x6e495d4b, 0x09166dda⟩,
  ⟨0x02ef3a5f, 0x1cfa5eb0, 0xd958b529, 0x0d936bab, 0x5da10665, 0x6c49db9f, 0xc2fa99b1, 0x6e495d4b⟩,
  ⟨0xb0eab1c5, 0x02ef3a5f, 0x1cfa5eb0, 0xd958b529, 0xf6d93952, 0x5da10665, 0x6c49db9f, 0xc2fa99b1⟩,
  ⟨0x0bfba73c, 0xb0eab1c5, 0x02ef3a5f, 0x1cfa5eb0, 0x8b99e3a9, 0xf6d93952, 0x5da10665, 0x6c49db9f⟩,
  ⟨0x4bd1df96, 0x0bfba73c, 0xb0eab1c5, 0x02ef3a5f, 0x905e44ac, 0x8b99e3a9, 0xf6d93952, 0x5da10665⟩,
  ⟨0x9907f1b6, 0x4bd1df96, 0x0bfba73c, 0xb0eab1c5, 0x66c3043d, 0x905e44ac, 0x8b99e3a9, 0xf6d93952⟩,
  ⟨0xecde4e0d, 0x9907f1b6, 0x4bd1df96, 0x0bfba73c, 0x5dc119e6, 0x66c3043d, 0x905e44ac, 0x8b99e3a9⟩,
  ⟨0x2f11c939, 0xecde4e0d, 0x9907f1b6, 0x4bd1df96, 0xfed4ce1d, 0x5dc119e6, 0x66c3043d, 0x905e44ac⟩,
  ⟨0xd949682b, 0x2f11c939, 0xecde4e0d, 0x9907f1b6, 0x32d99008, 0xfed4ce1d, 0x5dc119e6, 0x66c3043d⟩,
  ⟨0xadca7a96, 0xd949682b, 0x2f11c939, 0xecde4e0d, 0xc6cce4ff, 0x32d99008, 0xfed4ce1d, 0x5dc119e6⟩,
  ⟨0x221b8a5a, 0xadca7a96, 0xd949682b, 0x2f11c939, 0x0b82c5eb, 0xc6cce4ff, 0x32d99008, 0xfed4ce1d⟩,
  ⟨0x12d97845, 0x221b8a5a, 0xadca7a96, 0xd949682b, 0xe4213ca2, 0x0b82c5eb, 0xc6cce4ff, 0x32d99008⟩,
  ⟨0x2c794876, 0x12d97845, 0x221b8a5a, 0xadca7a96, 0xff6759ba, 0xe4213ca2, 0x0b82c5eb, 0xc6cce4ff⟩,
  ⟨0x8300fca2, 0x2c794876, 0x12d97845, 0x221b8a5a, 0xe0e3457c, 0xff6759ba, 0xe4213ca2, 0x0b82c5eb⟩,
  ⟨0xf2ad6322, 0x8300fca2, 0x2c794876, 0x12d97845, 0xcc48c7f3, 0xe0e3457c, 0xff6759ba, 0xe4213ca2⟩,
  ⟨0x0f154e11, 0xf2ad6322, 0x8300fca2, 0x2c794876, 0x6f9517cb, 0xcc48c7f3, 0xe0e3457c, 0xff6759ba⟩,
  ⟨0x104a7db4, 0x0f154e11, 0xf2ad6322, 0x8300fca2, 0x5348e8f6, 0x6f9517cb, 0xcc48c7f3, 0xe0e3457c⟩,
  ⟨0x0b3303a7, 0x104a7db4, 0x0f154e11, 0xf2ad6322, 0xbbe1c39a, 0x5348e8f6, 0x6f9517cb, 0xcc48c7f3⟩,
  ⟨0xd7354d5b, 0x0b3303a7, 0x104a7db4, 0x0f154e11, 0xaad55b6b, 0xbbe1c39a, 0x5348e8f6, 0x6f9517cb⟩,
  ⟨0xb736d7a6, 0xd7354d5b, 0x0b3303a7, 0x104a7db4, 0x68f25260, 0xaad55b6b, 0xbbe1c39a, 0x5348e8f6⟩,
  ⟨0x2748e5ec, 0xb736d7a6, 0xd7354d5b, 0x0b3303a7, 0xd4b58576, 0x68f25260, 0xaad55b6b, 0xbbe1c39a⟩,
  ⟨0xd8aabcf9, 0x2748e5ec, 0xb736d7a6, 0xd7354d5b, 0x27844711, 0xd4b58576, 0x68f25260, 0xaad55b6b⟩,
  ⟨0x1a6bcf6a, 0xd8aabcf9, 0x2748e5ec, 0xb736d7a6, 0xff5e99d0, 0x27844711, 0xd4b58576, 0x68f25260⟩,
  ⟨0x4eca6fa0, 0x1a6bcf6a, 0xd8aabcf9, 0x2748e5ec, 0x989ed071, 0xff5e99d0, 0x27844711, 0xd4b58576⟩,
  ⟨0xec02560a, 0x4eca6fa0, 0x1a6bcf6a, 0xd8aabcf9, 0x7151df8e, 0x989ed071, 0xff5e99d0, 0x27844711⟩,
  ⟨0xd9f0c115, 0xec02560a, 0x4eca6fa0, 0x1a6bcf6a, 0x624150c4, 0x7151df8e, 0x989ed071, 0xff5e99d0⟩,
  ⟨0x92952710, 0xd9f0c115, 0xec02560a, 0x4eca6fa0, 0x226806d6, 0x624150c4, 0x7151df8e, 0x989ed071⟩,
  ⟨0x20d4d0e4, 0x92952710, 0xd9f0c115, 0xec02560a, 0x4e515a4d, 0x226806d6, 0x624150c4, 0x7151df8e⟩,
  ⟨0x4348eb1f, 0x20d4d0e4, 0x92952710, 0xd9f0c115, 0xc21eddf9, 0x4e515a4d, 0x226806d6, 0x624150c4⟩,
  ⟨0x286fe5f0, 0x4348eb1f, 0x20d4d0e4, 0x92952710, 0x54076664, 0xc21eddf9, 0x4e515a4d, 0x226806d6⟩,
  ⟨0x1c4cddd9, 0x286fe5f0, 0x4348eb1f, 0x20d4d0e4, 0xf487a853, 0x54076664, 0xc21eddf9, 0x4e515a4d⟩,
  ⟨0xa9f181dd, 0x1c4cddd9, 0x286fe5f0, 0x4348eb1f, 0x27ccb387, 0xf487a853, 0x54076664, 0xc21eddf9⟩,
  ⟨0xb25cef29, 0xa9f181dd, 0x1c4cddd9, 0x286fe5f0, 0x2aa1bb13, 0x27ccb387, 0xf487a853, 0x54076664⟩,
  ⟨0x908c2123, 0xb25cef29, 0xa9f181dd, 0x1c4cddd9, 0x9a392956, 0x2aa1bb13, 0x27ccb387, 0xf487a853⟩,
  ⟨0x9ea7148b, 0x908c2123, 0xb25cef29, 0xa9f181dd, 0x2c5c4ed0, 0x9a392956, 0x2aa1bb13, 0x27ccb387⟩ ]

theorem sha256K_length : sha256K.length = 64 := rfl

theorem add32_lt_mod32 (a b : Word32) : add32 a b < MOD32 :=
  Nat.mod_lt (a + b) (by decide : 0 < MOD32)

private def nistEmptyBlock0 : List Word32 :=
  [0x80000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def nistAbcBlock0 : List Word32 :=
  [0x61626380, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24]

private def nist448Block0 : List Word32 :=
  [0x61626364, 0x62636465, 0x63646566, 0x64656667,
   0x65666768, 0x66676869, 0x6768696a, 0x68696a6b,
   0x696a6b6c, 0x6a6b6c6d, 0x6b6c6d6e, 0x6c6d6e6f,
   0x6d6e6f70, 0x6e6f7071, 0x80000000, 0]

private def nist448Block1 : List Word32 :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 448]

theorem sha256_empty_nist : sha256Bytes [] = nistEmptyDigest := by
  have hblk : sha256Bytes [] = compressBlock sha256IV nistEmptyBlock0 :=
    sha256Bytes_one_block [] nistEmptyBlock0 rfl ⟨0x80, (sha256Pad []).tail, rfl⟩ rfl
  rw [hblk, compressBlock_of_trace sha256IV nistEmptyBlock0 nistEmptyWExt0 nistEmptyStates0 rfl rfl]
  rfl

theorem sha256_abc_nist : sha256Bytes nistAbcBytes = nistAbcDigest := by
  have hblk : sha256Bytes nistAbcBytes = compressBlock sha256IV nistAbcBlock0 :=
    sha256Bytes_one_block nistAbcBytes nistAbcBlock0 rfl ⟨0x61, (sha256Pad nistAbcBytes).tail, rfl⟩ rfl
  rw [hblk, compressBlock_of_trace sha256IV nistAbcBlock0 nistAbcWExt0 nistAbcStates0 rfl rfl]
  rfl

private def nist448P0 : List Nat :=
  nist448BitBytes ++ (0x80 :: mkZeroBytes 7)

private def nist448P1 : List Nat :=
  mkZeroBytes 56 ++ uint64BigEndianBytes 448

theorem sha256_448bit_nist : sha256Bytes nist448BitBytes = nist448BitDigest := by
  have hpad : sha256Pad nist448BitBytes = nist448P0 ++ nist448P1 := by
    have h0 : sha256Pad nist448BitBytes =
        nist448BitBytes ++ (0x80 :: (mkZeroBytes (7 + 56) ++ uint64BigEndianBytes 448)) := rfl
    rw [h0, mkZeroBytes_add 7 56, List.append_assoc, ← List.cons_append, ← List.append_assoc]
    rfl
  have hblk :
      sha256Bytes nist448BitBytes =
      compressBlock (compressBlock sha256IV nist448Block0) nist448Block1 :=
    sha256Bytes_two_blocks_split nist448BitBytes nist448P0 nist448P1 nist448Block0 nist448Block1
      hpad rfl rfl
      ⟨0x61, nist448P0.tail, rfl⟩ rfl
      ⟨0x00, nist448P1.tail, rfl⟩ rfl
  have hmid : compressBlock sha256IV nist448Block0 = nist448Mid0 := by
    rw [compressBlock_of_trace sha256IV nist448Block0 nist448WExt0 nist448States0 rfl rfl]
    rfl
  rw [hblk, hmid, compressBlock_of_trace nist448Mid0 nist448Block1 nist448WExt1 nist448States1 rfl rfl]
  rfl

end ConstellationCore.CryptoPrim
-- END AMALGAMATED MODULE: ConstellationCore.CryptoPrim

-- ============================================================================
-- BEGIN AMALGAMATED MODULE: ConstellationCore.ByteSec (lean/ConstellationCore/ByteSec.lean)
-- sha256: 1cd715a9e9df75ee5249dc197a718ef04a2ac45c2fcc46963daa321efc67a5eb
-- ============================================================================
/-
  ConstellationCore.ByteSec — Pillar 6: Pure-Init ASCII Byte-Slice Security-Parser Primitives
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound, zero sorryAx).
  Axiom ceiling: strictly <= {propext}.

  Unifies the recurring security-parser invariants across quad-lingual CodeCert stacks
  (bounded slice/window arithmetic, ASCII control-byte & CRLF header sanitization,
  path-traversal & separator confinement, and HTTP CL/TE framing invariants) over raw
  `List Nat` ASCII byte slices (`0 ≤ b ≤ 255`).
-/

namespace ConstellationCore.ByteSec

/-! ### Internal Constructive Boolean Helpers (Zero Axioms) -/

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => exact Bool.noConfusion h

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => exact Bool.noConfusion h

private theorem bool_not_eq_true_iff_false {b : Bool} (h : (!b) = true) : b = false := by
  cases b with
  | false => rfl
  | true => exact Bool.noConfusion h

private theorem bool_eq_false_of_not_true {b : Bool} (h : b = true → False) : b = false := by
  cases b with
  | false => rfl
  | true => exact False.elim (h rfl)

private theorem mem_append_left {α : Type u} {x : α} {xs ys : List α} (h : x ∈ xs) :
    x ∈ xs ++ ys := by
  induction xs with
  | nil => cases h
  | cons hd tl ih =>
    cases h with
    | head => exact List.Mem.head (tl ++ ys)
    | tail _ htl => exact List.Mem.tail hd (ih htl)

private theorem mem_append_right {α : Type u} {x : α} (xs : List α) {ys : List α} (h : x ∈ ys) :
    x ∈ xs ++ ys := by
  induction xs with
  | nil => exact h
  | cons hd tl ih => exact List.Mem.tail hd ih

private theorem mem_of_mem_append {α : Type u} {x : α} {xs ys : List α} (h : x ∈ xs ++ ys) :
    x ∈ xs ∨ x ∈ ys := by
  induction xs with
  | nil => exact Or.inr h
  | cons hd tl ih =>
    cases h with
    | head => exact Or.inl (List.Mem.head tl)
    | tail _ htl =>
      cases ih htl with
      | inl hx => exact Or.inl (List.Mem.tail hd hx)
      | inr hy => exact Or.inr hy

/-! ### 1. Bounded Slice & Window Arithmetic -/

def sliceInBounds (off len cap : Nat) : Bool :=
  decide (off + len ≤ cap)

def noOverflowWindow (off len cap : Nat) : Prop :=
  off ≤ cap ∧ len ≤ cap ∧ off + len ≤ cap

theorem sliceInBounds_sound (off len cap : Nat)
    (h : sliceInBounds off len cap = true) : noOverflowWindow off len cap := by
  have hle : off + len ≤ cap := of_decide_eq_true h
  exact ⟨Nat.le_trans (Nat.le_add_right off len) hle,
         Nat.le_trans (Nat.le_add_left len off) hle,
         hle⟩

theorem sliceInBounds_complete (off len cap : Nat)
    (h : noOverflowWindow off len cap) : sliceInBounds off len cap = true :=
  decide_eq_true h.2.2

theorem sliceInBounds_iff (off len cap : Nat) :
    sliceInBounds off len cap = true ↔ noOverflowWindow off len cap :=
  ⟨sliceInBounds_sound off len cap, sliceInBounds_complete off len cap⟩

theorem subwindow_safe (off len cap subOff subLen : Nat)
    (hwin : sliceInBounds off len cap = true)
    (hsub : sliceInBounds subOff subLen len = true) :
    sliceInBounds (off + subOff) subLen cap = true := by
  have h1 : off + len ≤ cap := of_decide_eq_true hwin
  have h2 : subOff + subLen ≤ len := of_decide_eq_true hsub
  have h3 : off + (subOff + subLen) ≤ off + len := Nat.add_le_add_left h2 off
  have h4 : (off + subOff) + subLen ≤ cap := by
    rw [Nat.add_assoc]
    exact Nat.le_trans h3 h1
  exact decide_eq_true h4

theorem prefix_suffix_partition_safe (off len cap split : Nat)
    (hwin : sliceInBounds off len cap = true) (hsp : split ≤ len) :
    sliceInBounds off split cap = true ∧
    sliceInBounds (off + split) (len - split) cap = true := by
  have h1 : off + len ≤ cap := of_decide_eq_true hwin
  have hpre : off + split ≤ cap := Nat.le_trans (Nat.add_le_add_left hsp off) h1
  have hsuf : (off + split) + (len - split) ≤ cap := by
    rw [Nat.add_assoc, Nat.add_sub_of_le hsp]
    exact h1
  exact ⟨decide_eq_true hpre, decide_eq_true hsuf⟩

/-! ### 2. ASCII Control-Byte & CRLF Injection Prevention -/

def isByte (b : Nat) : Bool :=
  decide (b ≤ 255)

def isCrLf (b : Nat) : Bool :=
  decide (b = 13 ∨ b = 10)

def isNullByte (b : Nat) : Bool :=
  decide (b = 0)

def isHeaderCtl (b : Nat) : Bool :=
  decide ((b < 32 ∧ b ≠ 9) ∨ b = 127)

def allBytes : List Nat → Bool
  | [] => true
  | b :: bs => isByte b && allBytes bs

def noCrLfInject : List Nat → Bool
  | [] => true
  | b :: bs => !isCrLf b && noCrLfInject bs

def noCtlHeader : List Nat → Bool
  | [] => true
  | b :: bs => !isHeaderCtl b && noCtlHeader bs

def headerSanitized (bs : List Nat) : Bool :=
  allBytes bs && noCtlHeader bs

private theorem allBytes_append (xs ys : List Nat) :
    allBytes (xs ++ ys) = (allBytes xs && allBytes ys) := by
  induction xs with
  | nil =>
    show allBytes ys = (true && allBytes ys)
    cases allBytes ys <;> rfl
  | cons hd tl ih =>
    show (isByte hd && allBytes (tl ++ ys)) = ((isByte hd && allBytes tl) && allBytes ys)
    rw [ih]
    cases isByte hd <;> cases allBytes tl <;> cases allBytes ys <;> rfl

theorem noCrLfInject_sound (bs : List Nat) (h : noCrLfInject bs = true) :
    ∀ b, b ∈ bs → b ≠ 13 ∧ b ≠ 10 := by
  induction bs with
  | nil =>
    intro b hb
    cases hb
  | cons hd tl ih =>
    have hhd : (!isCrLf hd) = true := bool_and_left h
    have htl : noCrLfInject tl = true := bool_and_right h
    intro b hb
    cases hb with
    | head =>
      have hf : isCrLf hd = false := bool_not_eq_true_iff_false hhd
      have hne : ¬(hd = 13 ∨ hd = 10) := of_decide_eq_false hf
      exact ⟨fun h13 => hne (Or.inl h13), fun h10 => hne (Or.inr h10)⟩
    | tail _ hmem => exact ih htl b hmem

theorem noCrLfInject_append (xs ys : List Nat) :
    noCrLfInject (xs ++ ys) = (noCrLfInject xs && noCrLfInject ys) := by
  induction xs with
  | nil =>
    show noCrLfInject ys = (true && noCrLfInject ys)
    cases noCrLfInject ys <;> rfl
  | cons hd tl ih =>
    show (!isCrLf hd && noCrLfInject (tl ++ ys)) = ((!isCrLf hd && noCrLfInject tl) && noCrLfInject ys)
    rw [ih]
    cases isCrLf hd <;> cases noCrLfInject tl <;> cases noCrLfInject ys <;> rfl

theorem noCtlHeader_sound (bs : List Nat) (h : noCtlHeader bs = true) :
    ∀ b, b ∈ bs → ¬((b < 32 ∧ b ≠ 9) ∨ b = 127) := by
  induction bs with
  | nil =>
    intro b hb
    cases hb
  | cons hd tl ih =>
    have hhd : (!isHeaderCtl hd) = true := bool_and_left h
    have htl : noCtlHeader tl = true := bool_and_right h
    intro b hb
    cases hb with
    | head =>
      exact of_decide_eq_false (bool_not_eq_true_iff_false hhd)
    | tail _ hmem => exact ih htl b hmem

private theorem not_crlf_of_not_ctl (b : Nat) (h : (!isHeaderCtl b) = true) :
    (!isCrLf b) = true := by
  have hnotctl : ¬((b < 32 ∧ b ≠ 9) ∨ b = 127) :=
    of_decide_eq_false (bool_not_eq_true_iff_false h)
  have hnotcrlf : ¬(b = 13 ∨ b = 10) := by
    intro hc
    cases hc with
    | inl h13 =>
      rw [h13] at hnotctl
      exact hnotctl (Or.inl ⟨by decide, by decide⟩)
    | inr h10 =>
      rw [h10] at hnotctl
      exact hnotctl (Or.inl ⟨by decide, by decide⟩)
  have hf : isCrLf b = false := decide_eq_false hnotcrlf
  rw [hf]
  rfl

theorem noCtlHeader_implies_noCrLf (bs : List Nat) (h : noCtlHeader bs = true) :
    noCrLfInject bs = true := by
  induction bs with
  | nil => rfl
  | cons hd tl ih =>
    show (!isCrLf hd && noCrLfInject tl) = true
    have hhd : (!isCrLf hd) = true := not_crlf_of_not_ctl hd (bool_and_left h)
    have htl : noCrLfInject tl = true := ih (bool_and_right h)
    rw [hhd, htl]
    rfl

theorem headerSanitized_rejects_smuggling (pfx sfx : List Nat) :
    headerSanitized (pfx ++ (13 :: 10 :: sfx)) = false := by
  apply bool_eq_false_of_not_true
  intro hsan
  have hctl : noCtlHeader (pfx ++ (13 :: 10 :: sfx)) = true := bool_and_right hsan
  have hcrlf : noCrLfInject (pfx ++ (13 :: 10 :: sfx)) = true :=
    noCtlHeader_implies_noCrLf _ hctl
  have hmem : (13 : Nat) ∈ pfx ++ (13 :: 10 :: sfx) :=
    mem_append_right pfx (List.Mem.head (10 :: sfx))
  exact (noCrLfInject_sound _ hcrlf 13 hmem).1 rfl

/-! ### 3. Path-Traversal & Separator Confinement -/

def isPathSep (b : Nat) : Bool :=
  decide (b = 47 ∨ b = 92)

def isDot (b : Nat) : Bool :=
  decide (b = 46)

def noNullBytes : List Nat → Bool
  | [] => true
  | b :: bs => !isNullByte b && noNullBytes bs

def noBackslash : List Nat → Bool
  | [] => true
  | b :: bs => decide (b ≠ 92) && noBackslash bs

inductive DotState where
  | segStart
  | oneDot
  | twoDots
  | midSeg
  deriving DecidableEq, Repr

def dotStep (st : DotState) (b : Nat) : DotState :=
  if isPathSep b then
    .segStart
  else if isDot b then
    match st with
    | .segStart => .oneDot
    | .oneDot   => .twoDots
    | .twoDots  => .midSeg
    | .midSeg   => .midSeg
  else
    .midSeg

def hasDotDotSegState : DotState → List Nat → Bool
  | st, [] => decide (st = .twoDots)
  | st, b :: bs =>
      if isPathSep b && decide (st = .twoDots) then
        true
      else
        hasDotDotSegState (dotStep st b) bs

def hasDotDotSeg (bs : List Nat) : Bool :=
  hasDotDotSegState .segStart bs

def pathNormalizedSafe (bs : List Nat) : Bool :=
  allBytes bs && noNullBytes bs && noBackslash bs && !hasDotDotSeg bs

def isPrefixOf : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => decide (a = b) && isPrefixOf as bs

def joinPath (root rel : List Nat) : List Nat :=
  root ++ (47 :: rel)

def confinedUnderRoot (root rel : List Nat) : Bool :=
  pathNormalizedSafe root && pathNormalizedSafe rel

private theorem noNullBytes_append (xs ys : List Nat) :
    noNullBytes (xs ++ ys) = (noNullBytes xs && noNullBytes ys) := by
  induction xs with
  | nil =>
    show noNullBytes ys = (true && noNullBytes ys)
    cases noNullBytes ys <;> rfl
  | cons hd tl ih =>
    show (!isNullByte hd && noNullBytes (tl ++ ys)) = ((!isNullByte hd && noNullBytes tl) && noNullBytes ys)
    rw [ih]
    cases isNullByte hd <;> cases noNullBytes tl <;> cases noNullBytes ys <;> rfl

private theorem noBackslash_append (xs ys : List Nat) :
    noBackslash (xs ++ ys) = (noBackslash xs && noBackslash ys) := by
  induction xs with
  | nil =>
    show noBackslash ys = (true && noBackslash ys)
    cases noBackslash ys <;> rfl
  | cons hd tl ih =>
    show (decide (hd ≠ 92) && noBackslash (tl ++ ys)) =
      ((decide (hd ≠ 92) && noBackslash tl) && noBackslash ys)
    rw [ih]
    cases decide (hd ≠ 92) <;> cases noBackslash tl <;> cases noBackslash ys <;> rfl

theorem noNullBytes_sound (bs : List Nat) (h : noNullBytes bs = true) :
    ∀ b, b ∈ bs → b ≠ 0 := by
  induction bs with
  | nil =>
    intro b hb
    cases hb
  | cons hd tl ih =>
    have hhd : (!isNullByte hd) = true := bool_and_left h
    have htl : noNullBytes tl = true := bool_and_right h
    intro b hb
    cases hb with
    | head => exact of_decide_eq_false (bool_not_eq_true_iff_false hhd)
    | tail _ hmem => exact ih htl b hmem

theorem noBackslash_sound (bs : List Nat) (h : noBackslash bs = true) :
    ∀ b, b ∈ bs → b ≠ 92 := by
  induction bs with
  | nil =>
    intro b hb
    cases hb
  | cons hd tl ih =>
    have hhd : decide (hd ≠ 92) = true := bool_and_left h
    have htl : noBackslash tl = true := bool_and_right h
    intro b hb
    cases hb with
    | head => exact of_decide_eq_true hhd
    | tail _ hmem => exact ih htl b hmem

theorem pathNormalizedSafe_no_dotdot (bs : List Nat)
    (h : pathNormalizedSafe bs = true) : hasDotDotSeg bs = false :=
  bool_not_eq_true_iff_false (bool_and_right h)

theorem pathNormalizedSafe_no_null (bs : List Nat)
    (h : pathNormalizedSafe bs = true) : ∀ b, b ∈ bs → b ≠ 0 := by
  have h1 : (allBytes bs && noNullBytes bs && noBackslash bs) = true := bool_and_left h
  have h2 : (allBytes bs && noNullBytes bs) = true := bool_and_left h1
  exact noNullBytes_sound bs (bool_and_right h2)

theorem pathNormalizedSafe_no_backslash (bs : List Nat)
    (h : pathNormalizedSafe bs = true) : ∀ b, b ∈ bs → b ≠ 92 := by
  have h1 : (allBytes bs && noNullBytes bs && noBackslash bs) = true := bool_and_left h
  exact noBackslash_sound bs (bool_and_right h1)

theorem isPrefixOf_append (xs ys : List Nat) :
    isPrefixOf xs (xs ++ ys) = true := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    show (decide (hd = hd) && isPrefixOf tl (tl ++ ys)) = true
    rw [decide_eq_true rfl, ih]
    rfl

private theorem hasDotDotSegState_append_slash (root rel : List Nat) :
    ∀ st : DotState, hasDotDotSegState st root = false →
      hasDotDotSegState st (root ++ (47 :: rel)) = hasDotDotSegState .segStart rel := by
  induction root with
  | nil =>
    intro st h
    have hnot2 : decide (st = .twoDots) = false := h
    show (if isPathSep 47 && decide (st = .twoDots) then true
          else hasDotDotSegState (dotStep st 47) rel) = hasDotDotSegState .segStart rel
    have hsep47 : isPathSep 47 = true := by decide
    have hstep47 : dotStep st 47 = .segStart := by
      unfold dotStep
      rw [hsep47]
      rfl
    rw [hsep47, hnot2, hstep47]
    rfl
  | cons b bs ih =>
    intro st h
    show (if isPathSep b && decide (st = .twoDots) then true
          else hasDotDotSegState (dotStep st b) (bs ++ (47 :: rel))) =
         hasDotDotSegState .segStart rel
    cases hc : (isPathSep b && decide (st = .twoDots)) with
    | true =>
      have hcontra : (if isPathSep b && decide (st = .twoDots) then true
                      else hasDotDotSegState (dotStep st b) bs) = false := h
      rw [hc] at hcontra
      exact Bool.noConfusion hcontra
    | false =>
      have hnext : hasDotDotSegState (dotStep st b) bs = false := by
        have h' : (if isPathSep b && decide (st = .twoDots) then true
                   else hasDotDotSegState (dotStep st b) bs) = false := h
        rw [hc] at h'
        exact h'
      exact ih (dotStep st b) hnext

theorem confinedUnderRoot_sound (root rel : List Nat)
    (h : confinedUnderRoot root rel = true) :
    pathNormalizedSafe (joinPath root rel) = true ∧
    isPrefixOf root (joinPath root rel) = true ∧
    (∀ b, b ∈ joinPath root rel → b ≠ 0 ∧ b ≠ 92) ∧
    hasDotDotSeg (joinPath root rel) = false := by
  have hroot : pathNormalizedSafe root = true := bool_and_left h
  have hrel : pathNormalizedSafe rel = true := bool_and_right h
  have hr1 : (allBytes root && noNullBytes root && noBackslash root) = true := bool_and_left hroot
  have hr2 : (allBytes root && noNullBytes root) = true := bool_and_left hr1
  have hrBytes : allBytes root = true := bool_and_left hr2
  have hrNull : noNullBytes root = true := bool_and_right hr2
  have hrBs : noBackslash root = true := bool_and_right hr1
  have hrDd : hasDotDotSeg root = false := pathNormalizedSafe_no_dotdot root hroot
  have hl1 : (allBytes rel && noNullBytes rel && noBackslash rel) = true := bool_and_left hrel
  have hl2 : (allBytes rel && noNullBytes rel) = true := bool_and_left hl1
  have hlBytes : allBytes rel = true := bool_and_left hl2
  have hlNull : noNullBytes rel = true := bool_and_right hl2
  have hlBs : noBackslash rel = true := bool_and_right hl1
  have hlDd : hasDotDotSeg rel = false := pathNormalizedSafe_no_dotdot rel hrel
  have hJoinBytes : allBytes (joinPath root rel) = true := by
    unfold joinPath
    rw [allBytes_append, hrBytes]
    show (true && (isByte 47 && allBytes rel)) = true
    have hb47 : isByte 47 = true := by decide
    rw [hb47, hlBytes]
    rfl
  have hJoinNull : noNullBytes (joinPath root rel) = true := by
    unfold joinPath
    rw [noNullBytes_append, hrNull]
    show (true && (!isNullByte 47 && noNullBytes rel)) = true
    have hn47 : isNullByte 47 = false := by decide
    rw [hn47, hlNull]
    rfl
  have hJoinBs : noBackslash (joinPath root rel) = true := by
    unfold joinPath
    rw [noBackslash_append, hrBs]
    show (true && (decide (47 ≠ 92) && noBackslash rel)) = true
    have hbs47 : decide (47 ≠ 92) = true := by decide
    rw [hbs47, hlBs]
    rfl
  have hJoinDd : hasDotDotSeg (joinPath root rel) = false := by
    unfold hasDotDotSeg joinPath
    rw [hasDotDotSegState_append_slash root rel .segStart hrDd]
    exact hlDd
  have hJoinSafe : pathNormalizedSafe (joinPath root rel) = true := by
    unfold pathNormalizedSafe
    rw [hJoinBytes, hJoinNull, hJoinBs, hJoinDd]
    rfl
  refine ⟨hJoinSafe, isPrefixOf_append root (47 :: rel), ?_, hJoinDd⟩
  intro b hb
  exact ⟨noNullBytes_sound _ hJoinNull b hb, noBackslash_sound _ hJoinBs b hb⟩

/-! ### 4. Framing & Mutual-Exclusion State Invariants -/

def clTeExclusive (hasCL hasTE : Bool) : Bool :=
  !(hasCL && hasTE)

def frameBoundOk (declared payload maxFrame : Nat) : Bool :=
  decide (declared ≤ maxFrame ∧ payload ≤ declared)

theorem clTeExclusive_rejects_dual_framing (hasCL hasTE : Bool)
    (h : clTeExclusive hasCL hasTE = true) :
    ¬(hasCL = true ∧ hasTE = true) := by
  intro ⟨hcl, hte⟩
  rw [hcl, hte] at h
  exact Bool.noConfusion h

theorem frameBoundOk_sound (declared payload maxFrame : Nat)
    (h : frameBoundOk declared payload maxFrame = true) :
    payload ≤ declared ∧ declared ≤ maxFrame ∧ payload ≤ maxFrame := by
  have hconj : declared ≤ maxFrame ∧ payload ≤ declared := of_decide_eq_true h
  exact ⟨hconj.2, hconj.1, Nat.le_trans hconj.2 hconj.1⟩

end ConstellationCore.ByteSec
-- END AMALGAMATED MODULE: ConstellationCore.ByteSec

-- ============================================================================
-- BEGIN AMALGAMATED MODULE: ConstellationCore.AbstractEqSat (lean/ConstellationCore/AbstractEqSat.lean)
-- sha256: 1a3c16ac2c596432d1faf7c2cf683b778f5d50b06cf53df3fe1c097e01d5abdd
-- ============================================================================
/-
  ConstellationCore.AbstractEqSat — Pillar 7: Equality Saturation as an Abstract Interpretation
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound, zero sorryAx).
  Axiom ceiling: strictly <= {propext}.

  Formalizes flow-sensitive abstract-interpretation equality saturation (arXiv:2612.00698)
  for preorder e-graphs (`NeuralDecompile`, `dred-egglog`):
    1. 3-state `Sign` abstract lattice (`pos`, `nonNeg`, `unknown`) with join/add/mul/sq/abs
    2. Symbolic term language `ATerm` and abstract interpreter `evalSign` with soundness
    3. Contextual preorder rewrite & algebraic inequality kernel (weighted Young, 2x2 Schur PSD,
       abs triangle, additive/multiplicative monotonic lifting)
    4. Executable BFS/chain preorder certificate checker `checkLeChain` with inductive soundness
-/

namespace ConstellationCore.AbstractEqSat

/-! ### Internal Constructive Helpers (Zero `Classical.choice`, Zero `Quot.sound`) -/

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

private theorem int_add_pos_nonneg {x y : Int} (hx : (0 : Int) < x) (hy : (0 : Int) ≤ y) :
    (0 : Int) < x + y := by
  have h1 : (0 : Int) + 0 < x + 0 := by
    rw [Int.add_zero, Int.add_zero]
    exact hx
  have h2 : x + 0 ≤ x + y := Int.add_le_add_left hy x
  rw [Int.add_zero] at h1
  exact Int.lt_of_lt_of_le h1 h2

private theorem int_add_nonneg_pos {x y : Int} (hx : (0 : Int) ≤ x) (hy : (0 : Int) < y) :
    (0 : Int) < x + y := by
  rw [Int.add_comm]
  exact int_add_pos_nonneg hy hx

private theorem int_add_nonneg_nonneg {x y : Int} (hx : (0 : Int) ≤ x) (hy : (0 : Int) ≤ y) :
    (0 : Int) ≤ x + y := by
  have h := ConstellationCore.RatQ.int_add_le_add hx hy
  rw [Int.add_zero] at h
  exact h

/-- Constructive integer absolute value by pattern matching (0 axioms, no `dite`). -/
def intAbs : Int → Int
  | Int.ofNat n => Int.ofNat n
  | Int.negSucc n => Int.ofNat (n + 1)

/-! ### 1. Three-State `Sign` Abstract Domain Lattice -/

inductive Sign where
  | pos
  | nonNeg
  | unknown
  deriving DecidableEq, Repr

def Sign.holds : Sign → Int → Prop
  | .pos, v => (0 : Int) < v
  | .nonNeg, v => (0 : Int) ≤ v
  | .unknown, _ => True

def Sign.join : Sign → Sign → Sign
  | .pos, .pos => .pos
  | .pos, .nonNeg => .nonNeg
  | .pos, .unknown => .unknown
  | .nonNeg, .pos => .nonNeg
  | .nonNeg, .nonNeg => .nonNeg
  | .nonNeg, .unknown => .unknown
  | .unknown, .pos => .unknown
  | .unknown, .nonNeg => .unknown
  | .unknown, .unknown => .unknown

def Sign.add : Sign → Sign → Sign
  | .pos, .pos => .pos
  | .pos, .nonNeg => .pos
  | .pos, .unknown => .unknown
  | .nonNeg, .pos => .pos
  | .nonNeg, .nonNeg => .nonNeg
  | .nonNeg, .unknown => .unknown
  | .unknown, .pos => .unknown
  | .unknown, .nonNeg => .unknown
  | .unknown, .unknown => .unknown

def Sign.mul : Sign → Sign → Sign
  | .pos, .pos => .pos
  | .pos, .nonNeg => .nonNeg
  | .pos, .unknown => .unknown
  | .nonNeg, .pos => .nonNeg
  | .nonNeg, .nonNeg => .nonNeg
  | .nonNeg, .unknown => .unknown
  | .unknown, .pos => .unknown
  | .unknown, .nonNeg => .unknown
  | .unknown, .unknown => .unknown

def Sign.sq : Sign → Sign
  | .pos => .pos
  | .nonNeg => .nonNeg
  | .unknown => .nonNeg

def Sign.abs : Sign → Sign
  | .pos => .pos
  | .nonNeg => .nonNeg
  | .unknown => .nonNeg

def Sign.ofInt : Int → Sign
  | Int.ofNat 0 => .nonNeg
  | Int.ofNat (Nat.succ _) => .pos
  | Int.negSucc _ => .unknown

def Sign.isNonNeg : Sign → Bool
  | .pos => true
  | .nonNeg => true
  | .unknown => false

def Sign.isPos : Sign → Bool
  | .pos => true
  | .nonNeg => false
  | .unknown => false

theorem sign_join_comm (a b : Sign) : Sign.join a b = Sign.join b a := by
  cases a <;> cases b <;> rfl

theorem sign_join_idem (a : Sign) : Sign.join a a = a := by
  cases a <;> rfl

theorem sign_join_assoc (a b c : Sign) :
    Sign.join (Sign.join a b) c = Sign.join a (Sign.join b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem sign_join_sound_left {a b : Sign} {v : Int} (h : a.holds v) :
    (Sign.join a b).holds v := by
  cases a with
  | pos =>
    cases b with
    | pos => exact h
    | nonNeg => exact Int.le_of_lt h
    | unknown => exact True.intro
  | nonNeg =>
    cases b with
    | pos => exact h
    | nonNeg => exact h
    | unknown => exact True.intro
  | unknown =>
    cases b <;> exact True.intro

theorem sign_join_sound_right {a b : Sign} {v : Int} (h : b.holds v) :
    (Sign.join a b).holds v := by
  rw [sign_join_comm]
  exact sign_join_sound_left h

theorem sign_ofInt_sound (n : Int) : (Sign.ofInt n).holds n := by
  cases n with
  | ofNat k =>
    cases k with
    | zero => exact Int.le_refl 0
    | succ m => exact Int.ofNat_lt.mpr (Nat.zero_lt_succ m)
  | negSucc _ => exact True.intro

theorem sign_isNonNeg_sound {s : Sign} {v : Int}
    (hs : s.isNonNeg = true) (hv : s.holds v) : (0 : Int) ≤ v := by
  cases s with
  | pos => exact Int.le_of_lt hv
  | nonNeg => exact hv
  | unknown => exact Bool.noConfusion hs

theorem sign_add_sound {a b : Sign} {x y : Int}
    (hx : a.holds x) (hy : b.holds y) : (Sign.add a b).holds (x + y) := by
  cases a with
  | pos =>
    cases b with
    | pos => exact int_add_pos_nonneg hx (Int.le_of_lt hy)
    | nonNeg => exact int_add_pos_nonneg hx hy
    | unknown => exact True.intro
  | nonNeg =>
    cases b with
    | pos => exact int_add_nonneg_pos hx hy
    | nonNeg => exact int_add_nonneg_nonneg hx hy
    | unknown => exact True.intro
  | unknown =>
    cases b <;> exact True.intro

theorem sign_mul_sound {a b : Sign} {x y : Int}
    (hx : a.holds x) (hy : b.holds y) : (Sign.mul a b).holds (x * y) := by
  cases a with
  | pos =>
    cases b with
    | pos => exact ConstellationCore.RatQ.int_mul_pos hx hy
    | nonNeg => exact ConstellationCore.RatQ.int_mul_nonneg (Int.le_of_lt hx) hy
    | unknown => exact True.intro
  | nonNeg =>
    cases b with
    | pos => exact ConstellationCore.RatQ.int_mul_nonneg hx (Int.le_of_lt hy)
    | nonNeg => exact ConstellationCore.RatQ.int_mul_nonneg hx hy
    | unknown => exact True.intro
  | unknown =>
    cases b <;> exact True.intro

theorem sign_sq_sound {a : Sign} {x : Int} (hx : a.holds x) :
    (Sign.sq a).holds (x * x) := by
  cases a with
  | pos => exact ConstellationCore.RatQ.int_mul_pos hx hx
  | nonNeg => exact ConstellationCore.RatQ.int_sq_nonneg x
  | unknown => exact ConstellationCore.RatQ.int_sq_nonneg x

theorem intAbs_nonneg (x : Int) : (0 : Int) ≤ intAbs x := by
  cases x with
  | ofNat n => exact Int.natCast_nonneg n
  | negSucc n => exact Int.natCast_nonneg (n + 1)

theorem sign_abs_sound {a : Sign} {x : Int} (hx : a.holds x) :
    (Sign.abs a).holds (intAbs x) := by
  cases a with
  | pos =>
    cases x with
    | ofNat n => exact hx
    | negSucc n =>
      exact False.elim (Int.not_lt.mpr (Int.le_of_lt (Int.negSucc_lt_zero n)) hx)
  | nonNeg => exact intAbs_nonneg x
  | unknown => exact intAbs_nonneg x

/-! ### 2. Symbolic Term Language & Abstract Interpreter -/

inductive ATerm where
  | num (c : Int)
  | var (idx : Nat)
  | sq (t : ATerm)
  | abs (t : ATerm)
  | add (a b : ATerm)
  | mul (a b : ATerm)
  deriving DecidableEq, Repr

def evalTerm (env : Nat → Int) : ATerm → Int
  | .num c => c
  | .var i => env i
  | .sq t => let v := evalTerm env t; v * v
  | .abs t => intAbs (evalTerm env t)
  | .add a b => evalTerm env a + evalTerm env b
  | .mul a b => evalTerm env a * evalTerm env b

def evalSign (ctx : Nat → Sign) : ATerm → Sign
  | .num c => Sign.ofInt c
  | .var i => ctx i
  | .sq t => Sign.sq (evalSign ctx t)
  | .abs t => Sign.abs (evalSign ctx t)
  | .add a b => Sign.add (evalSign ctx a) (evalSign ctx b)
  | .mul a b => Sign.mul (evalSign ctx a) (evalSign ctx b)

def CtxSound (ctx : Nat → Sign) (env : Nat → Int) : Prop :=
  ∀ i, (ctx i).holds (env i)

theorem evalSign_sound (ctx : Nat → Sign) (env : Nat → Int) (hctx : CtxSound ctx env) :
    ∀ t : ATerm, (evalSign ctx t).holds (evalTerm env t)
  | .num c => sign_ofInt_sound c
  | .var i => hctx i
  | .sq t => sign_sq_sound (evalSign_sound ctx env hctx t)
  | .abs t => sign_abs_sound (evalSign_sound ctx env hctx t)
  | .add a b => sign_add_sound (evalSign_sound ctx env hctx a) (evalSign_sound ctx env hctx b)
  | .mul a b => sign_mul_sound (evalSign_sound ctx env hctx a) (evalSign_sound ctx env hctx b)

theorem evalSign_pos_imp_pos {ctx : Nat → Sign} {env : Nat → Int} {t : ATerm}
    (hctx : CtxSound ctx env) (h : evalSign ctx t = .pos) : (0 : Int) < evalTerm env t := by
  have hs := evalSign_sound ctx env hctx t
  rw [h] at hs
  exact hs

theorem evalSign_nonNeg_imp_nonNeg {ctx : Nat → Sign} {env : Nat → Int} {t : ATerm}
    (hctx : CtxSound ctx env) (h : (evalSign ctx t).isNonNeg = true) : (0 : Int) ≤ evalTerm env t :=
  sign_isNonNeg_sound h (evalSign_sound ctx env hctx t)

/-! ### 3. Contextual Preorder Rewrite & Algebraic Inequality Kernel -/

theorem le_intAbs_self (x : Int) : x ≤ intAbs x := by
  cases x with
  | ofNat n => exact Int.le_refl (Int.ofNat n)
  | negSucc n =>
    exact Int.le_trans (Int.le_of_lt (Int.negSucc_lt_zero n)) (Int.natCast_nonneg (n + 1))

private theorem neg_negSucc_eq (n : Nat) : -(Int.negSucc n) = Int.ofNat (n + 1) := rfl

theorem neg_le_intAbs (x : Int) : -x ≤ intAbs x := by
  cases x with
  | ofNat n =>
    have hneg : -(Int.ofNat n) ≤ (0 : Int) := by
      have h0 : (0 : Int) ≤ Int.ofNat n := Int.natCast_nonneg n
      have h1 := Int.neg_le_neg h0
      exact h1
    exact Int.le_trans hneg (Int.natCast_nonneg n)
  | negSucc n =>
    rw [neg_negSucc_eq n]
    exact Int.le_refl (Int.ofNat (n + 1))

private theorem intAbs_le_of_bounds {x b : Int} (h1 : x ≤ b) (h2 : -x ≤ b) : intAbs x ≤ b := by
  cases x with
  | ofNat n => exact h1
  | negSucc n =>
    rw [neg_negSucc_eq n] at h2
    exact h2

theorem intAbs_triangle (x y : Int) : intAbs (x + y) ≤ intAbs x + intAbs y := by
  have h1 : x + y ≤ intAbs x + intAbs y :=
    ConstellationCore.RatQ.int_add_le_add (le_intAbs_self x) (le_intAbs_self y)
  have h2 : -(x + y) ≤ intAbs x + intAbs y := by
    rw [Int.neg_add]
    exact ConstellationCore.RatQ.int_add_le_add (neg_le_intAbs x) (neg_le_intAbs y)
  exact intAbs_le_of_bounds h1 h2

theorem weighted_young_cleared (eps a b : Int) :
    2 * eps * a * b ≤ eps * eps * (a * a) + b * b := by
  have h := ConstellationCore.RatQ.int_am_gm (eps * a) b
  rw [ConstellationCore.RatQ.int_mul4 eps a eps a, ← Int.mul_assoc 2 eps a] at h
  exact h

theorem schur_2x2_psd_cleared {a b c : Int} (ha : (0 : Int) < a) (hdet : (0 : Int) ≤ a * c - b * b)
    (x y : Int) : (0 : Int) ≤ a * (x * x) + 2 * b * x * y + c * (y * y) := by
  have hsq1 : (0 : Int) ≤ (a * x + b * y) * (a * x + b * y) :=
    ConstellationCore.RatQ.int_sq_nonneg (a * x + b * y)
  have hsq2 : (0 : Int) ≤ (a * c - b * b) * (y * y) :=
    ConstellationCore.RatQ.int_mul_nonneg hdet (ConstellationCore.RatQ.int_sq_nonneg y)
  have hsum : (0 : Int) ≤ (a * x + b * y) * (a * x + b * y) + (a * c - b * b) * (y * y) :=
    int_add_nonneg_nonneg hsq1 hsq2
  have hid :
      (a * (x * x) + 2 * b * x * y + c * (y * y)) * a =
        (a * x + b * y) * (a * x + b * y) + (a * c - b * b) * (y * y) := by
    have t1 : (a * x + b * y) * (a * x + b * y) =
        ((a * x) * (a * x) + ((a * x) * (b * y) + (b * y) * (a * x))) + (b * y) * (b * y) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      rw [Int.add_assoc ((a * x) * (a * x)) ((a * x) * (b * y)) ((b * y) * (a * x) + (b * y) * (b * y))]
      rw [← Int.add_assoc ((a * x) * (b * y)) ((b * y) * (a * x)) ((b * y) * (b * y))]
      rw [← Int.add_assoc ((a * x) * (a * x)) ((a * x) * (b * y) + (b * y) * (a * x)) ((b * y) * (b * y))]
    have t2 : (a * x) * (a * x) = (a * (x * x)) * a := by
      rw [ConstellationCore.RatQ.int_mul4 a x a x, Int.mul_comm (a * a) (x * x),
          ← Int.mul_assoc, Int.mul_comm (x * x) a]
    have t3 : (a * x) * (b * y) = (b * x * y) * a := by
      rw [ConstellationCore.RatQ.int_mul4 a x b y, Int.mul_comm a b,
          Int.mul_assoc b a (x * y), Int.mul_comm a (x * y),
          ← Int.mul_assoc b (x * y) a, ← Int.mul_assoc b x y]
    have t4 : (b * y) * (a * x) = (b * x * y) * a := by
      rw [Int.mul_comm (b * y) (a * x), t3]
    have t5 : (b * y) * (b * y) = (b * b) * (y * y) :=
      ConstellationCore.RatQ.int_mul4 b y b y
    have t6 : (a * c - b * b) * (y * y) = (c * (y * y)) * a - (b * b) * (y * y) := by
      rw [Int.sub_mul, Int.mul_comm a c, Int.mul_assoc c a (y * y),
          Int.mul_comm a (y * y), ← Int.mul_assoc c (y * y) a]
    have t7 : (a * (x * x) + 2 * b * x * y + c * (y * y)) * a =
        (a * (x * x)) * a + (2 * b * x * y) * a + (c * (y * y)) * a := by
      rw [Int.add_mul, Int.add_mul]
    have t8 : (2 * b * x * y) * a = (b * x * y) * a + (b * x * y) * a := by
      have h11 : (2 : Int) = 1 + 1 := rfl
      rw [h11, Int.add_mul, Int.one_mul, Int.add_mul, Int.add_mul, Int.add_mul]
    have hcancel (p q r : Int) : (p + q) + (r - q) = p + r := by
      rw [Int.sub_eq_add_neg, Int.add_assoc p q (r + -q), Int.add_comm r (-q),
          ← Int.add_assoc q (-q) r, Int.add_right_neg, Int.zero_add]
    rw [t1, t2, t3, t4, t5, t6, t7, t8]
    exact (hcancel ((a * (x * x)) * a + ((b * x * y) * a + (b * x * y) * a))
      ((b * b) * (y * y)) ((c * (y * y)) * a)).symm
  have hmul : (0 : Int) * a ≤ (a * (x * x) + 2 * b * x * y + c * (y * y)) * a := by
    rw [Int.zero_mul, hid]
    exact hsum
  exact ConstellationCore.RatQ.int_le_of_mul_le_mul_right hmul ha

theorem add_mono_left {a b : Int} (c : Int) (h : a ≤ b) : c + a ≤ c + b :=
  Int.add_le_add_left h c

theorem add_mono_right {a b : Int} (c : Int) (h : a ≤ b) : a + c ≤ b + c :=
  Int.add_le_add_right h c

theorem neg_antimono {a b : Int} (h : a ≤ b) : -b ≤ -a :=
  Int.neg_le_neg h

theorem mul_nonneg_left {a b c : Int} (hc : (0 : Int) ≤ c) (h : a ≤ b) : c * a ≤ c * b :=
  ConstellationCore.RatQ.int_mul_le_mul_of_nonneg_left h hc

theorem mul_pos_strict_left {a b c : Int} (hc : (0 : Int) < c) (h : a < b) : c * a < c * b := by
  have hdiff : (0 : Int) < b - a := Int.sub_pos.mpr h
  have hprod : (0 : Int) < c * (b - a) := ConstellationCore.RatQ.int_mul_pos hc hdiff
  rw [Int.mul_sub] at hprod
  exact Int.sub_pos.mp hprod

/-! ### 4. Executable Preorder E-Graph Path Certificate Checker -/

/-- Non-overlapping constructive 1-step abstract-interpretation preorder rule checker (`a ≤ b`). -/
def checkLeStep (ctx : Nat → Sign) (a b : ATerm) : Bool :=
  if a == b then true
  else
    match a with
    | .num c =>
      match b with
      | .num d => decide (c ≤ d)
      | .var i =>
        match c with
        | Int.ofNat 0 => (evalSign ctx (.var i)).isNonNeg
        | Int.ofNat (Nat.succ _) => false
        | Int.negSucc _ => false
      | .sq t =>
        match c with
        | Int.ofNat 0 => (evalSign ctx (.sq t)).isNonNeg
        | Int.ofNat (Nat.succ _) => false
        | Int.negSucc _ => false
      | .abs t =>
        match c with
        | Int.ofNat 0 => (evalSign ctx (.abs t)).isNonNeg
        | Int.ofNat (Nat.succ m) => ATerm.num (Int.ofNat (Nat.succ m)) == t
        | Int.negSucc m => ATerm.num (Int.negSucc m) == t
      | .add u v =>
        match c with
        | Int.ofNat 0 => (evalSign ctx (.add u v)).isNonNeg
        | Int.ofNat (Nat.succ _) => false
        | Int.negSucc _ => false
      | .mul u v =>
        match c with
        | Int.ofNat 0 => (evalSign ctx (.mul u v)).isNonNeg
        | Int.ofNat (Nat.succ _) => false
        | Int.negSucc _ => false
    | .var i =>
      match b with
      | .abs u => ATerm.var i == u
      | .num _ => false
      | .var _ => false
      | .sq _ => false
      | .add _ _ => false
      | .mul _ _ => false
    | .sq t =>
      match b with
      | .abs u => ATerm.sq t == u
      | .num _ => false
      | .var _ => false
      | .sq _ => false
      | .add _ _ => false
      | .mul _ _ => false
    | .abs t =>
      match b with
      | .abs u => ATerm.abs t == u
      | .num _ => false
      | .var _ => false
      | .sq _ => false
      | .add _ _ => false
      | .mul _ _ => false
    | .add x y =>
      match b with
      | .abs u => ATerm.add x y == u
      | .add u v =>
        (x == u && checkLeStep ctx y v) || (y == v && checkLeStep ctx x u)
      | .num _ => false
      | .var _ => false
      | .sq _ => false
      | .mul _ _ => false
    | .mul c x =>
      match b with
      | .abs u => ATerm.mul c x == u
      | .mul d y =>
        c == d && (evalSign ctx c).isNonNeg && checkLeStep ctx x y
      | .num _ => false
      | .var _ => false
      | .sq _ => false
      | .add _ _ => false

theorem checkLeStep_sound (ctx : Nat → Sign) (env : Nat → Int) (hctx : CtxSound ctx env) :
    ∀ a b : ATerm, checkLeStep ctx a b = true → evalTerm env a ≤ evalTerm env b := by
  intro a
  induction a with
  | num c =>
    intro b h
    unfold checkLeStep at h
    cases heq : (ATerm.num c == b) with
    | true =>
      rw [eq_of_beq heq]
      exact Int.le_refl _
    | false =>
      rw [heq] at h
      cases b with
      | num d => exact of_decide_eq_true h
      | var i =>
        cases c with
        | ofNat n =>
          cases n with
          | zero => exact evalSign_nonNeg_imp_nonNeg hctx h
          | succ _ => exact Bool.noConfusion h
        | negSucc _ => exact Bool.noConfusion h
      | sq t =>
        cases c with
        | ofNat n =>
          cases n with
          | zero => exact evalSign_nonNeg_imp_nonNeg hctx h
          | succ _ => exact Bool.noConfusion h
        | negSucc _ => exact Bool.noConfusion h
      | abs t =>
        cases c with
        | ofNat n =>
          cases n with
          | zero => exact evalSign_nonNeg_imp_nonNeg hctx h
          | succ m =>
            have hbe : ATerm.num (Int.ofNat (Nat.succ m)) = t := eq_of_beq h
            rw [← hbe]
            exact le_intAbs_self _
        | negSucc m =>
          have hbe : ATerm.num (Int.negSucc m) = t := eq_of_beq h
          rw [← hbe]
          exact le_intAbs_self _
      | add u v =>
        cases c with
        | ofNat n =>
          cases n with
          | zero => exact evalSign_nonNeg_imp_nonNeg hctx h
          | succ _ => exact Bool.noConfusion h
        | negSucc _ => exact Bool.noConfusion h
      | mul u v =>
        cases c with
        | ofNat n =>
          cases n with
          | zero => exact evalSign_nonNeg_imp_nonNeg hctx h
          | succ _ => exact Bool.noConfusion h
        | negSucc _ => exact Bool.noConfusion h
  | var i =>
    intro b h
    unfold checkLeStep at h
    cases heq : (ATerm.var i == b) with
    | true =>
      rw [eq_of_beq heq]
      exact Int.le_refl _
    | false =>
      rw [heq] at h
      cases b with
      | abs u =>
        have hbe : ATerm.var i = u := eq_of_beq h
        rw [← hbe]
        exact le_intAbs_self _
      | num _ => exact Bool.noConfusion h
      | var _ => exact Bool.noConfusion h
      | sq _ => exact Bool.noConfusion h
      | add _ _ => exact Bool.noConfusion h
      | mul _ _ => exact Bool.noConfusion h
  | sq t _ =>
    intro b h
    unfold checkLeStep at h
    cases heq : (ATerm.sq t == b) with
    | true =>
      rw [eq_of_beq heq]
      exact Int.le_refl _
    | false =>
      rw [heq] at h
      cases b with
      | abs u =>
        have hbe : ATerm.sq t = u := eq_of_beq h
        rw [← hbe]
        exact le_intAbs_self _
      | num _ => exact Bool.noConfusion h
      | var _ => exact Bool.noConfusion h
      | sq _ => exact Bool.noConfusion h
      | add _ _ => exact Bool.noConfusion h
      | mul _ _ => exact Bool.noConfusion h
  | abs t _ =>
    intro b h
    unfold checkLeStep at h
    cases heq : (ATerm.abs t == b) with
    | true =>
      rw [eq_of_beq heq]
      exact Int.le_refl _
    | false =>
      rw [heq] at h
      cases b with
      | abs u =>
        have hbe : ATerm.abs t = u := eq_of_beq h
        rw [← hbe]
        exact le_intAbs_self _
      | num _ => exact Bool.noConfusion h
      | var _ => exact Bool.noConfusion h
      | sq _ => exact Bool.noConfusion h
      | add _ _ => exact Bool.noConfusion h
      | mul _ _ => exact Bool.noConfusion h
  | add x y ihx ihy =>
    intro b h
    unfold checkLeStep at h
    cases heq : (ATerm.add x y == b) with
    | true =>
      rw [eq_of_beq heq]
      exact Int.le_refl _
    | false =>
      rw [heq] at h
      cases b with
      | abs u =>
        have hbe : ATerm.add x y = u := eq_of_beq h
        rw [← hbe]
        exact le_intAbs_self _
      | add u v =>
        cases bool_or_cases h with
        | inl hl =>
          have hxu : x = u := eq_of_beq (bool_and_left hl)
          have hyv : evalTerm env y ≤ evalTerm env v := ihy v (bool_and_right hl)
          rw [hxu]
          exact add_mono_left (evalTerm env u) hyv
        | inr hr =>
          have hyv : y = v := eq_of_beq (bool_and_left hr)
          have hxu : evalTerm env x ≤ evalTerm env u := ihx u (bool_and_right hr)
          rw [hyv]
          exact add_mono_right (evalTerm env v) hxu
      | num _ => exact Bool.noConfusion h
      | var _ => exact Bool.noConfusion h
      | sq _ => exact Bool.noConfusion h
      | mul _ _ => exact Bool.noConfusion h
  | mul c x _ ihx =>
    intro b h
    unfold checkLeStep at h
    cases heq : (ATerm.mul c x == b) with
    | true =>
      rw [eq_of_beq heq]
      exact Int.le_refl _
    | false =>
      rw [heq] at h
      cases b with
      | abs u =>
        have hbe : ATerm.mul c x = u := eq_of_beq h
        rw [← hbe]
        exact le_intAbs_self _
      | mul d y =>
        have hleft := bool_and_left h
        have hxy_b := bool_and_right h
        have hcd : c = d := eq_of_beq (bool_and_left hleft)
        have hcnn : (0 : Int) ≤ evalTerm env c := evalSign_nonNeg_imp_nonNeg hctx (bool_and_right hleft)
        have hxy : evalTerm env x ≤ evalTerm env y := ihx y hxy_b
        rw [← hcd]
        exact mul_nonneg_left hcnn hxy
      | num _ => exact Bool.noConfusion h
      | var _ => exact Bool.noConfusion h
      | sq _ => exact Bool.noConfusion h
      | add _ _ => exact Bool.noConfusion h

def checkLeChain (ctx : Nat → Sign) : ATerm → List ATerm → Bool
  | _, [] => true
  | cur, nxt :: rest => checkLeStep ctx cur nxt && checkLeChain ctx nxt rest

def lastTerm : ATerm → List ATerm → ATerm
  | cur, [] => cur
  | _, nxt :: rest => lastTerm nxt rest

theorem checkLeChain_sound (ctx : Nat → Sign) (env : Nat → Int) (hctx : CtxSound ctx env) :
    ∀ (steps : List ATerm) (start : ATerm),
      checkLeChain ctx start steps = true →
      evalTerm env start ≤ evalTerm env (lastTerm start steps)
  | [], start, _ => Int.le_refl (evalTerm env start)
  | nxt :: rest, start, h => by
    have hstep := checkLeStep_sound ctx env hctx start nxt (bool_and_left h)
    have hrest := checkLeChain_sound ctx env hctx rest nxt (bool_and_right h)
    exact Int.le_trans hstep hrest

theorem checkLeChain_append (ctx : Nat → Sign) (start : ATerm) (p1 p2 : List ATerm) :
    checkLeChain ctx start (p1 ++ p2) =
      (checkLeChain ctx start p1 && checkLeChain ctx (lastTerm start p1) p2) := by
  induction p1 generalizing start with
  | nil =>
    show checkLeChain ctx start p2 = (true && checkLeChain ctx start p2)
    cases checkLeChain ctx start p2 <;> rfl
  | cons nxt rest ih =>
    show (checkLeStep ctx start nxt && checkLeChain ctx nxt (rest ++ p2)) =
         ((checkLeStep ctx start nxt && checkLeChain ctx nxt rest) &&
          checkLeChain ctx (lastTerm nxt rest) p2)
    rw [ih nxt]
    cases checkLeStep ctx start nxt <;> cases checkLeChain ctx nxt rest <;>
      cases checkLeChain ctx (lastTerm nxt rest) p2 <;> rfl

end ConstellationCore.AbstractEqSat
-- END AMALGAMATED MODULE: ConstellationCore.AbstractEqSat
