import Parameters
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity

/-! Charging both the number of nonidentity moves and their total cost. -/
open Finset
namespace DEPIR
noncomputable section

variable {I Y F : Type*} [Fintype Y] [Fintype I] [DecidableEq I]
    {N : ℕ} [NeZero N]

def mass (u v : ℝ) (c : ℕ) : ℝ := u ^ (if 0 < c then 1 else 0 : ℕ) * v^c

theorem volume (cost : I → Y → ℕ) (R B : ℕ) {u v Z : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hZ : ∀ i, (∑ y, mass u v (cost i y)) ≤ Z) :
    ((permitted cost R B).card : ℝ) * (u^R * v^(R+B)) ≤ Z ^ Fintype.card I := by
  let f (i : I) (y : Y) := mass u v (cost i y)
  have h0 (i : I) (y : Y) : 0 ≤ f i y := by unfold f mass; positivity
  calc
    _ = ∑ _y ∈ permitted cost R B, u^R * v^(R+B) := by simp
    _ ≤ ∑ y ∈ permitted cost R B, ∏ i, f i (y i) := by
      apply sum_le_sum
      intro y hy
      obtain ⟨h1,h2⟩ := (mem_filter.mp hy).2
      unfold f mass
      rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum]
      exact mul_le_mul (pow_le_pow_of_le_one hu hu' h1) (pow_le_pow_of_le_one hv hv' h2)
        (by positivity) (by positivity)
    _ ≤ ∑ y : I → Y, ∏ i, f i (y i) := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      exact fun y _ _ => prod_nonneg fun i _ => h0 i (y i)
    _ = ∏ i, ∑ y, f i y := (prod_of_sums f).symm
    _ ≤ ∏ _i : I, Z := by
      apply prod_le_prod
      · exact fun i _ => sum_nonneg fun y _ => h0 i y
      exact fun i _ => hZ i
    _ = _ := by simp

namespace Cycle
variable [CommGroup Y] [Field F] [DecidableEq F] [DecidableEq Y]
    (G : Cycle N Y F) (D : Split N F)

omit [DecidableEq Y] in
lemma count_small (a : ℕ) [NeZero a] (x : Y) :
    (∑ y, if G.χ (x⁻¹*y)^a = 1 then (1:ℝ) else 0) ≤ a := by
  rw [sum_boole]
  let T := univ.filter fun y => G.χ (x⁻¹*y)^a = 1
  let f : T → rootsOfUnity a F := fun y =>
    ⟨Units.mk0 (G.χ (x⁻¹*y.val)) (G.nz _), (mem_rootsOfUnity _ _).mpr (by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val]
      exact (mem_filter.mp y.property).2)⟩
  have hi : Function.Injective f := by
    intro y z he
    have h1 : G.χ (x⁻¹*y.val) = G.χ (x⁻¹*z.val) :=
      congrArg (fun v : rootsOfUnity a F => (v.val : F)) he
    exact Subtype.ext (mul_left_cancel (G.inj h1))
  have ht := (Nat.card_le_card_of_injective f hi).trans (card_rootsOfUnity F a)
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at ht
  exact_mod_cast ht

/-- The single-coordinate polynomial, written with real subtraction. -/
def enumerator (N a b : ℕ) (u v : ℝ) : ℝ :=
  1 + ((a:ℝ) + b - 2)*u*v + ((N:ℝ)+1-a-b)*u*v^2

lemma single_mass (ha : D.a ≠ 0) (hb : D.b ≠ 0) (z : F) (x : Y) {u v : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    (∑ y, mass u v (G.toll D z x y)) ≤ enumerator N D.a D.b u v := by
  let : NeZero D.a := ⟨ha⟩
  let : NeZero D.b := ⟨hb⟩
  let A (a : ℕ) (y : Y) := if G.χ (x⁻¹*y)^a = 1 then (1:ℝ) else 0
  let e := u*v - u*v^2
  let f := 1 - 2*u*v + u*v^2
  have he : 0 ≤ e := by
    have : 0 ≤ u * v * (1-v) := mul_nonneg (by positivity) (sub_nonneg.mpr hv')
    unfold e; linarith
  have hf : 0 ≤ f := by
    have : 0 ≤ u * (1-v)^2 := by positivity
    unfold f; linarith
  have ha0 (a : ℕ) (y : Y) : 0 ≤ A a y := by unfold A; split <;> simp
  calc
    _ ≤ ∑ y, (u*v^2 + e * (A D.a y + A D.b y) + f * (if y = x then 1 else 0)) := by
      apply sum_le_sum
      intro y _
      by_cases hz : z = 0
      · simp only [toll, hz, if_true, mass, show 0 < (2:ℕ) by decide, pow_one]
        apply le_trans (le_add_of_nonneg_right
          (mul_nonneg he (add_nonneg (ha0 D.a y) (ha0 D.b y))))
        exact le_add_of_nonneg_right (mul_nonneg hf (by split <;> simp))
      by_cases hy : y = x
      · subst y
        simp [toll, hz, mass, A, e, f, inv_mul_cancel₀ (G.nz x)]; linarith
      by_cases p : G.χ (x⁻¹*y) ^ D.a = 1 <;>
        by_cases q : G.χ (x⁻¹*y) ^ D.b = 1 <;>
        simp only [toll, hz, hy, A, p, q, if_false, if_true, false_or, or_true, true_or,
          mass, Nat.zero_lt_succ, pow_one, mul_zero, add_zero, zero_add, mul_one] <;>
        unfold e at * <;> linarith
    _ ≤ (N:ℝ) * (u*v^2) + e * (D.a + (D.b:ℝ)) + f := by
      rw [sum_add_distrib, sum_add_distrib, sum_const, ← mul_sum, ← mul_sum, sum_add_distrib]
      simp only [card_univ, G.size, nsmul_eq_mul, sum_ite_eq', mem_univ, if_true,
        mul_one]
      exact add_le_add_left (add_le_add_right
        (mul_le_mul_of_nonneg_left (add_le_add (G.count_small D.a x) (G.count_small D.b x)) he)
        _) _
    _ = _ := by unfold e f enumerator; ring

theorem two_factor_bound (ha : D.a ≠ 0) (hb : D.b ≠ 0)
    (R B : ℕ) (z : I → F) (x : I → Y) {u v : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    ((permitted (fun i => G.toll D (z i) (x i)) R B).card : ℝ) * (u^R * v^(R+B))
      ≤ (enumerator N D.a D.b u v)^Fintype.card I :=
  volume _ R B hu hu' hv hv' fun i =>
    G.single_mass D ha hb (z i) (x i) hu hu' hv hv'

end Cycle
end
end DEPIR
