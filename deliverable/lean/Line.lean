import TwoFactors
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! The polynomial on the query line, its Hasse expansion and the actual
finite address formula for all of its requested Taylor coefficients. -/

open Finset Polynomial
namespace DEPIR
noncomputable section
variable {F I Y : Type*} [Field F] [Fintype I] [DecidableEq I]
    {N : ℕ} [NeZero N]

def orders (I : Type*) [Fintype I] [DecidableEq I] (N E l : ℕ) : Finset (I → ℕ) :=
  (Fintype.piFinset (fun _ : I => range (E*N+1))).filter fun j => l = ∑ i, j i

def along (E : ℕ) (u r : I → F) (S : Finset (I → ZMod N))
    (c : (I → ZMod N) → F) : F[X] :=
  ∑ k ∈ S, C (c k) * ∏ i, (C (r i)*X + C (u i)) ^ (E*(k i).val)

def atNode (u r : I → F) (t : F) : I → F := fun i => u i + t * r i

omit [DecidableEq I] [NeZero N] in
lemma line_degree (E : ℕ) (u r : I → F) {S : Finset (I → ZMod N)}
    (c : (I → ZMod N) → F) {D : ℕ} (hD : ∀ k ∈ S, (∑ i, (k i).val) ≤ D) :
    (along E u r S c).natDegree ≤ E*D := by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  apply le_trans (natDegree_C_mul_le _ _)
  apply le_trans (natDegree_prod_le _ _)
  apply le_trans _ (Nat.mul_le_mul_left E (hD k hk))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  apply le_trans natDegree_pow_le
  have ha : (C (r i)*X + C (u i)).natDegree ≤ 1 := by
    apply le_trans (natDegree_add_le _ _)
    exact max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp)
  exact (Nat.mul_le_mul_left _ ha).trans (by simp)

lemma expand_power (E : ℕ) (z r : F) (k : ZMod N) :
    (C r * X + C z) ^ (E*k.val) =
      ∑ j ∈ range (E*N+1), C (jet N E j z r k) * X^j := by
  rw [add_pow]
  have hb : E*k.val ≤ E*N := Nat.mul_le_mul_left _ k.val_lt.le
  let term := fun j => C (jet N E j z r k) * X^j
  calc
    _ = ∑ j ∈ range (E*k.val+1), term j := by
      apply sum_congr rfl
      intro j _
      simp only [term, jet, map_mul, map_pow, map_natCast, mul_pow]
      ring
    _ = _ := by
      apply sum_subset (range_mono (Nat.add_le_add_right hb 1))
      intro j _ hj
      have lt : E*k.val < j := by simp only [mem_range] at hj; omega
      simp [term, jet, Nat.choose_eq_zero_of_lt lt]

theorem expand_product (E l : ℕ) (z r : I → F) (k : I → ZMod N) :
    (∏ i, (C (r i) * X + C (z i)) ^ (E*(k i).val)).coeff l =
      ∑ j ∈ orders I N E l, ∏ i, jet N E (j i) (z i) (r i) (k i) := by
  simp_rw [expand_power]
  rw [prod_univ_sum, finsetSum_coeff, orders, sum_filter]
  apply sum_congr rfl
  intro j _
  rw [prod_mul_distrib, ← map_prod, prod_pow_eq_pow_sum, coeff_C_mul_X_pow]

omit [DecidableEq I] [NeZero N] in
theorem translate_line (E : ℕ) (u r : I → F) (S : Finset (I → ZMod N))
    (c : (I → ZMod N) → F) (t : F) :
    taylor t (along E u r S c) = along E (atNode u r t) r S c := by
  unfold along
  have hi (i : I) :
      taylorAlgHom t (C (r i)*X+C (u i)) = C (r i)*X+C (atNode u r t i) := by
    change taylor t (C (r i)*X+C (u i)) = _
    simp only [map_add, taylor_mul, taylor_C, taylor_X, atNode, map_mul]
    ring
  change taylorAlgHom t _ = _
  rw [map_sum]
  apply sum_congr rfl
  intro k _
  rw [map_mul, map_prod]
  have hc : taylorAlgHom t (C (c k)) = C (c k) := taylor_C _ _
  rw [hc]
  simp_rw [map_pow, hi]

theorem expansion (E l : ℕ) (u r : I → F) (S : Finset (I → ZMod N))
    (c : (I → ZMod N) → F) (t : F) :
    (taylor t (along E u r S c)).coeff l =
      ∑ j ∈ orders I N E l, ∑ k ∈ S,
        c k * ∏ i, jet N E (j i) (atNode u r t i) (r i) (k i) := by
  rw [translate_line, along, finsetSum_coeff, sum_comm (s := orders I N E l)]
  apply sum_congr rfl
  intro k _
  rw [coeff_C_mul, expand_product, mul_sum]

namespace Cycle
variable [CommGroup Y] [Fintype Y] (G : Cycle N Y F)

omit [DecidableEq I] in
lemma target (E : ℕ) (u r : I → F) (v : I → Y) (hv : ∀ i, G.χ (v i) = (u i)^E)
    (S : Finset (I → ZMod N)) (c : (I → ZMod N) → F) :
    (along E u r S c).eval 0 = grid G.ev S c v := by
  unfold along grid
  simp only [eval_finsetSum, eval_mul, eval_C, eval_prod, eval_pow, eval_add, eval_X,
    mul_zero, zero_add, ev, hv, pow_mul]

variable [DecidableEq Y] [DecidableEq F] (D : Split N F)

/-- A specification by an explicit sum, equivalent to multiplying the
two-variable generating polynomials.  Only the displayed table entries occur. -/
def recovered (E R B l : ℕ) (z r : I → F) (x : I → Y) (T : (I → Y) → F) : F :=
  ∑ j ∈ orders I N E l,
    ∑ y ∈ permitted (fun i => G.toll D (z i) (x i)) R B,
        T y * weight (fun i => G.localWeight D E (j i) (z i) (r i) (x i)) B y

theorem recovered_correct (E R B l : ℕ) (u r : I → F) (t : F)
    (x : I → Y) (hx : ∀ i, atNode u r t i ≠ 0 → G.χ (x i) = (atNode u r t i)^E)
    {S : Finset (I → ZMod N)} (c : (I → ZMod N) → F)
    (hk : ∀ k ∈ S, ones (D.bad ∘ k) ≤ B)
    (hl : l + 2 * ones (fun i => decide (atNode u r t i = 0)) ≤ R) :
    G.recovered D E R B l (atNode u r t) r x (grid G.ev S c) =
    (taylor t (along E u r S c)).coeff l := by
  rw [expansion]
  apply sum_congr rfl
  intro j hj
  apply G.decode_orders D E j _ r x hx c hk
  rwa [← (mem_filter.mp hj).2]

end Cycle
end
end DEPIR
