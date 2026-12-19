import Truncation
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The cyclic grid.  We take a multiplicative group Y equipped with an
injective labeling by field elements and a generator separating exponents.
This covers subgroups as well as the whole group of nonzero elements. -/

open Finset
namespace DEPIR
noncomputable section

variable {Y F : Type*} [CommGroup Y] [Fintype Y] [Field F]
  {N : ℕ} [NeZero N]

structure Cycle (N : ℕ) [NeZero N] (Y F : Type*) [CommGroup Y] [Fintype Y] [Field F] where
  χ : Y →* F
  inj : Function.Injective χ
  size : Fintype.card Y = N
  valid : (N : F) ≠ 0
  period : ∀ d, χ d ^ N = 1
  generator : ∃ g, Function.Injective (fun k : ZMod N => χ g ^ k.val)

namespace Cycle
variable (G : Cycle N Y F)

lemma nz (d : Y) : G.χ d ≠ 0 := by
  intro h
  have : G.χ d * G.χ d⁻¹ = 1 := by rw [← map_mul]; simp
  rw [h, zero_mul] at this
  exact zero_ne_one this

def ev (d : Y) (k : ZMod N) : F := G.χ d ^ k.val

lemma ev_ne (d : Y) (k : ZMod N) : G.ev d k ≠ 0 :=
  pow_ne_zero _ (G.nz d)

lemma ev_mul (d e : Y) (k : ZMod N) : G.ev (d*e) k = G.ev d k * G.ev e k := by
  simp [ev, mul_pow]

lemma pow_mod (d : Y) (a : ℕ) : G.χ d ^ (a % N) = G.χ d ^ a := by
  calc
    G.χ d ^ (a % N) = G.χ d ^ (a % N) * (G.χ d ^ N) ^ (a / N) := by
      rw [G.period]; simp
    _ = G.χ d ^ a := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

lemma ev_shift (d : Y) (k : ZMod N) (a : ℕ) :
    G.ev d (k + a) = G.ev d k * G.χ d ^ a := by
  unfold ev
  rw [ZMod.val_add, G.pow_mod, pow_add, ZMod.val_natCast, G.pow_mod]

def spectrum (A : ZMod N → F) (d : Y) : F :=
  (∑ k, A k / G.ev d k) / (N : F)

lemma orthogonal (k l : ZMod N) :
    (∑ d, G.ev d k / G.ev d l) = if k = l then (N : F) else 0 := by
  classical
  by_cases h : k = l
  · subst l
    simp [div_self (G.ev_ne _ _), G.size]
  rw [if_neg h]
  obtain ⟨g,hg⟩ := G.generator
  let r := G.ev g k / G.ev g l
  have hr : r ≠ 1 := fun e => h (hg ((div_eq_one_iff_eq (G.ev_ne g l)).mp e))
  let f := fun d => G.ev d k / G.ev d l
  have he : r * ∑ d, f d = ∑ d, f d := by
    rw [mul_sum, ← Equiv.sum_comp (Equiv.mulLeft g) f]
    apply sum_congr rfl
    intro d _
    change r * f d = f (g*d)
    simp only [r, f, ev_mul, mul_div_mul_comm]
  have hz : (r - 1) * (∑ d, f d) = 0 := by rw [sub_mul, he, one_mul, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hr)

theorem inversion (A : ZMod N → F) (k : ZMod N) :
    (∑ d, G.ev d k * G.spectrum A d) = A k := by
  calc
    _ = (∑ d, ∑ l, A l * (G.ev d k / G.ev d l)) / (N : F) := by
      rw [sum_div]
      apply sum_congr rfl
      intro d _
      rw [spectrum, ← mul_div_assoc, mul_sum]
      congr 1
      apply sum_congr rfl
      intro l _
      ring
    _ = (∑ l, A l * (if k = l then (N : F) else 0)) / (N : F) := by
      rw [sum_comm]
      simp_rw [← mul_sum, G.orthogonal]
    _ = A k := by simp [mul_ite, G.valid]

theorem period_support (A : ZMod N → F) (a : ℕ)
    (ha : ∀ k, A (k + a) = A k) (d : Y) (hd : G.χ d ^ a ≠ 1) :
    G.spectrum A d = 0 := by
  let f := fun k => A k / G.ev d k
  have he : (∑ k, f k) * G.χ d ^ a = ∑ k, f k := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight (a : ZMod N)) f]
    rw [sum_mul]
    apply sum_congr rfl
    intro k _
    change f (k + a) * _ = f k
    simp only [f, ha, G.ev_shift]
    have he0 := G.ev_ne d k
    have he1 := G.nz d
    field_simp
  have hz : (∑ k, f k) * (G.χ d ^ a - 1) = 0 := by rw [mul_sub, he, mul_one, sub_self]
  have h := (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hd)
  exact (congrArg (· / (N : F)) h).trans (zero_div _)

/-- Dilate the base point and apply a scalar to a Fourier expansion. -/
def shifted (x : Y) (c : F) (A : ZMod N → F) (y : Y) :=
  c * G.spectrum A (x⁻¹*y)

lemma shifted_sum (x : Y) (c : F) (A : ZMod N → F) (k : ZMod N) :
    (∑ y, G.ev y k * G.shifted x c A y) = G.ev x k * c * A k := by
  conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft x)]
  conv_rhs => rw [← G.inversion A k]
  rw [mul_sum]
  apply sum_congr rfl
  intro d _
  change G.ev (x*d) k * G.shifted x c A (x*d) = _
  simp only [shifted, inv_mul_cancel_left, ev_mul]
  ring

lemma spectrum_add (A B : ZMod N → F) (d : Y) :
    G.spectrum (A + B) d = G.spectrum A d + G.spectrum B d := by
  simp [spectrum, add_div, sum_add_distrib]

theorem split_support (A B : ZMod N → F) (a b : ℕ)
    (hA : ∀ k, A (k + a) = A k) (hB : ∀ k, B (k + b) = B k)
    (d : Y) (hd : G.spectrum (A + B) d ≠ 0) :
    G.χ d ^ a = 1 ∨ G.χ d ^ b = 1 := by
  by_contra! h
  exact hd (by rw [spectrum_add, G.period_support A a hA d h.1,
    G.period_support B b hB d h.2, add_zero])

end Cycle
end
end DEPIR
