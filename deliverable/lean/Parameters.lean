import Retrieval
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Data.ZMod.Basic

/-! Explicit primitives for the two-factor instances. -/
namespace DEPIR
noncomputable section

variable {F : Type*} [Field F] {N : ℕ} [NeZero N]

/-- The full multiplicative grid for q=N+1. -/
def fullCycle (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F = N + 1) : Cycle N Fˣ F where
  χ := Units.coeHom F
  inj := Units.val_injective
  size := by rw [Fintype.card_units, hq, Nat.add_sub_cancel]
  valid := by
    have h := FiniteField.cast_card_eq_zero F
    rw [hq, Nat.cast_add, Nat.cast_one] at h
    intro h0
    rw [h0, zero_add] at h
    exact one_ne_zero h
  period := by
    intro d
    have h := FiniteField.pow_card_sub_one_eq_one (d : F) d.ne_zero
    rw [hq, Nat.add_sub_cancel] at h
    exact h
  generator := by
    obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
    rw [Nat.card_eq_fintype_card, Fintype.card_units, hq, Nat.add_sub_cancel] at hg
    refine ⟨g, ?_⟩
    intro k l h
    have h' : g ^ k.val = g ^ l.val := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
      exact h
    have ht : IsPrimitiveRoot g N := hg ▸ IsPrimitiveRoot.orderOf g
    exact ZMod.val_injective N (ht.pow_inj k.val_lt l.val_lt h')

/-- Lift one CRT digit. The inverse is in the digit ring. -/
def digit (a b : ℕ) [NeZero a] (ha : a ∣ N) (c : ℤ) (k : ZMod N) : ℕ :=
  (((ZMod.castHom ha (ZMod a)) k - (c : ZMod a)) * (b : ZMod a)⁻¹).val

omit [NeZero N] in
lemma digit_period (a b : ℕ) [NeZero a] (ha : a ∣ N) (c : ℤ) (k : ZMod N) :
    digit a b ha c (k+a) = digit a b ha c k := by
  simp only [digit, map_add, map_natCast, ZMod.natCast_self, add_zero]

def liftInt (a b : ℕ) [NeZero a] [NeZero b] (ha : a ∣ N) (hb : b ∣ N)
    (c : ℤ) (k : ZMod N) : ℤ :=
  c + b * (digit a b ha c k : ℤ) + a * (digit b a hb c k : ℤ)

/-- This is a split for any shift, also if the factors are unbalanced.
Coprimality matters for the fraction of exceptions. -/
def crtSplit (F : Type*) [Field F] (a b : ℕ) [NeZero a] [NeZero b]
    (ha : a ∣ N) (hb : b ∣ N) (c : ℤ) : Split N F where
  a := a
  b := b
  left := fun k => (c : F) + b * (digit a b ha c k : F)
  right := fun k => a * (digit b a hb c k : F)
  pleft := by intro k; rw [digit_period]
  pright := by intro k; rw [digit_period]
  bad := fun k => decide (liftInt a b ha hb c k ≠ (k.val : ℤ))
  agree := by
    intro k h
    have he := not_not.mp (of_decide_eq_false h)
    simpa only [liftInt, Int.cast_add, Int.cast_mul, Int.cast_natCast] using
      congrArg (Int.cast (R := F)) he

end
end DEPIR
