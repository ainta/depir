import Cyclic

/-! Explicit local weights for the two-factor construction.  At a nonzero
coordinate z, x is its E-th power in the cyclic grid, while at zero x is
arbitrary.  A and C in the paper are combined here by using subtraction. -/

open Finset
namespace DEPIR
noncomputable section

variable {Y F I : Type*} [CommGroup Y] [Fintype Y] [Field F]
   {N : ℕ} [NeZero N] [Fintype I] [DecidableEq I]

/-- These are the only properties of the chosen integer lift used by the decoder.
The agreement hypothesis is imposed only at the nonexceptional exponents. -/
structure Split (N : ℕ) [NeZero N] (F : Type*) [Field F] where
  a : ℕ
  b : ℕ
  left : ZMod N → F
  right : ZMod N → F
  pleft : ∀ k, left (k + a) = left k
  pright : ∀ k, right (k + b) = right k
  bad : ZMod N → Bool
  agree : ∀ k, bad k = false → left k + right k = (k.val : F)

def jet (N : ℕ) [NeZero N] (E j : ℕ) (z r : F) (k : ZMod N) : F :=
  z ^ (E*k.val-j) * (Nat.choose (E*k.val) j : F) * r ^ j

namespace Cycle

variable (G : Cycle N Y F) (D : Split N F) [DecidableEq Y] [DecidableEq F]

def coeff (E j : ℕ) (k : ZMod N) : F := ↑((E*k.val).choose j)

def approx (E j : ℕ) : ZMod N → F :=
  if j = 1 then fun k => (E : F) * (D.left + D.right) k
  else coeff E j

omit [DecidableEq F] in
lemma approx_ok {k : ZMod N} (h : D.bad k = false) (E j : ℕ) :
    approx D E j k = (coeff E j k : F) := by
  by_cases hj : j = 1
  · subst j
    simp [approx, coeff, D.agree k h]
  simp [approx, hj]

/-- Each probe address is charged 0, 1 or 2. -/
def toll (z : F) (x y : Y) : ℕ :=
  if z = 0 then 2 else if y = x then 0
  else if G.χ (x⁻¹*y) ^ D.a = 1 ∨ G.χ (x⁻¹*y) ^ D.b = 1 then 1 else 2

def localWeight (E j : ℕ) (z r : F) (x : Y) (b : Bool) (y : Y) : F :=
  if z = 0 then if b then 0 else G.spectrum (jet N E j z r) y
  else if j = 0 then if b then 0 else if y = x then 1 else 0
  else
    let factor := r^j / z^j
    let ordinary := G.shifted x factor (approx D E j) y
    if b then G.shifted x factor (coeff E j) y - ordinary else ordinary

omit [DecidableEq Y] [DecidableEq F] in
lemma true_formula (E j : ℕ) {z : F} (hz : z ≠ 0) (r : F)
    (x : Y) (hx : G.χ x = z^E) (k : ZMod N) :
    G.ev x k * (r^j / z^j) * coeff E j k = jet N E j z r k := by
  unfold ev coeff jet
  rw [hx, ← pow_mul]
  by_cases hj : E*k.val < j
  · simp [Nat.choose_eq_zero_of_lt hj]
  have hj' := le_of_not_gt hj
  have hp : z^(E*k.val-j) * z^j = z^(E*k.val) := by
    rw [← pow_add, Nat.sub_add_cancel hj']
  field_simp
  rw [← hp]
  ring

lemma sum_branch (E j : ℕ) (z r : F) (x : Y) (hx : z ≠ 0 → G.χ x = z^E)
    (k : ZMod N) :
    (∑ b, ∑ y, G.ev y k * G.localWeight D E j z r x b y) =
    jet N E j z r k := by
  rw [Fintype.sum_bool]
  by_cases hz : z = 0
  · simp only [localWeight, hz, if_true, Bool.false_eq_true, if_false, mul_zero,
      sum_const_zero, zero_add]
    exact G.inversion _ _
  by_cases hj : j = 0
  · subst j
    simp [localWeight, hz, jet, ev, hx hz, pow_mul]
  simp only [localWeight, hz, hj, if_false, if_true, Bool.false_eq_true,
    mul_sub, sum_sub_distrib, sub_add_cancel]
  rw [G.shifted_sum, G.true_formula E j hz r x (hx hz) k]

lemma correction_zero (E j : ℕ) (z r : F) (x : Y)
    (k : ZMod N) (h : D.bad k = false) :
    (∑ y, G.ev y k * G.localWeight D E j z r x true y) = 0 := by
  by_cases hz : z = 0
  · simp [localWeight, hz]
  by_cases hj : j = 0
  · simp [localWeight, hj]
  simp only [localWeight, hz, hj, if_false, if_true, mul_sub,
    sum_sub_distrib, shifted_sum, approx_ok D h, sub_self]

lemma local_cost (E j : ℕ) (z r : F) (x : Y) (b : Bool) (y : Y)
    (hw : G.localWeight D E j z r x b y ≠ 0) :
    (if 0 < G.toll D z x y then 1 else 0 : ℕ) ≤ j + (decide (z=0)).toNat ∧
    G.toll D z x y ≤ j + 2 * (decide (z=0)).toNat + b.toNat := by
  by_cases hz : z = 0
  · simp [toll, hz]; omega
  by_cases he : y = x
  · simp [toll, hz, he]
  by_cases hj : j = 0
  · simp [localWeight, hz, hj, he] at hw
  by_cases hs : G.χ (x⁻¹*y) ^ D.a = 1 ∨ G.χ (x⁻¹*y) ^ D.b = 1
  · simp only [toll, hz, he, hs, if_true, if_false]; simp; omega
  have htwo : 2 ≤ j + b.toNat := by
    cases b
    · by_contra h
      have hj' : j = 1 := by simp at h; omega
      subst j
      have hsp : G.spectrum (D.left + D.right) (x⁻¹*y) = 0 := by
        by_contra hn
        exact hs (G.split_support D.left D.right D.a D.b D.pleft D.pright _ hn)
      have hap : G.spectrum (approx D E 1) (x⁻¹*y) = 0 := by
        have hm : G.spectrum (approx D E 1) (x⁻¹*y) =
            (E:F) * G.spectrum (D.left + D.right) (x⁻¹*y) := by
          simp only [spectrum, approx, if_true, mul_div_assoc, ← mul_sum]
        rw [hm, hsp, mul_zero]
      simp [localWeight, hz, shifted, hap] at hw
    · simp; omega
  simp only [toll, hz, he, hs, if_false]; simp; omega

/-- One exact multivariate coefficient by reading only permitted positions.
The same address set works simultaneously for all admissible j and slopes r. -/
theorem decode_orders (E : ℕ) (j : I → ℕ) (z r : I → F) (x : I → Y)
    (hx : ∀ i, z i ≠ 0 → G.χ (x i) = (z i)^E)
    {S : Finset (I → ZMod N)} (c : (I → ZMod N) → F) {B R : ℕ}
    (hk : ∀ k ∈ S, ones (D.bad ∘ k) ≤ B)
    (horder : (∑ i, j i) + 2 * ones (fun i => decide (z i = 0)) ≤ R) :
    (∑ y ∈ permitted (fun i => G.toll D (z i) (x i)) R B,
      grid G.ev S c y *
        weight (fun i => G.localWeight D E (j i) (z i) (r i) (x i)) B y)
    = ∑ k ∈ S, c k * ∏ i, jet N E (j i) (z i) (r i) (k i) := by
  apply decode c hk
  · intro i a h
    exact G.correction_zero D E (j i) (z i) (r i) (x i) a h
  · intro i a
    exact G.sum_branch D E (j i) (z i) (r i) (x i) (hx i) a
  · apply two_budgets horder
    intro i b y
    exact G.local_cost D E (j i) (z i) (r i) (x i) b y

end Cycle
end
end DEPIR
