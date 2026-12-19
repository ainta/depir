import Truncation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Real.Basic

/-! Algebraic degree bounds for both determinant arguments. Indices I are
the positions of one alternating group as well as its input monomials.
Each resulting row is a constant linear combination of polynomial rows.
In Appendix C each row family is indexed by a Taylor order. -/
open Matrix Finset Polynomial
namespace DEPIR.Alternating
noncomputable section

variable {I R A F : Type*} [Fintype I] [DecidableEq I] [Fintype R] [Field F]

def mix (D : I → R → I → F[X]) (c : I → R → F) : Matrix I I F[X] :=
  Matrix.of fun i j => ∑ r, C (c i r) * D i r j

theorem row_formula (M : Matrix I I F[X]) :
    M.det = ∑ σ : Equiv.Perm I, ((Equiv.Perm.sign σ : ℤ) : F[X]) * ∏ i, M i (σ i) := by
  rw [← Matrix.det_transpose M,Matrix.det_apply']
  rfl

theorem expansion (D : I → R → I → F[X]) (c : I → R → F) :
    (mix D c).det = ∑ r : I → R, (∏ i, C (c i (r i))) *
      (Matrix.of fun i j => D i (r i) j).det := by
  have hm (r : I → R) :
      (∏ i, C (c i (r i))) * (Matrix.of fun i j => D i (r i) j).det =
      (Matrix.of fun i j => C (c i (r i)) * D i (r i) j).det :=
    (Matrix.det_mul_column (fun i => C (c i (r i))) (Matrix.of fun i j => D i (r i) j)).symm
  simp_rw [hm,row_formula,mix,Matrix.of_apply,prod_of_sums,mul_sum]
  rw [sum_comm]

/-- A nonzero coefficient survives some row choice *after* all cancellations
within the corresponding determinant. -/
theorem choose_rows (D : I → R → I → F[X]) (c : I → R → F) (d : ℕ)
    (hn : (mix D c).det.coeff d ≠ 0) :
    ∃ r : I → R, (Matrix.of fun i j => D i (r i) j).det.coeff d ≠ 0 := by
  rw [expansion,finsetSum_coeff] at hn
  obtain ⟨r,_,hr⟩ := exists_ne_zero_of_sum_ne_zero hn
  refine ⟨r,?_⟩
  rw [← map_prod,coeff_C_mul] at hr
  exact right_ne_zero_of_mul hr

theorem choose_columns (M : Matrix I I F[X]) (d : ℕ) (hn : M.det.coeff d ≠ 0) :
    ∃ σ : Equiv.Perm I, (∀ i, M i (σ i) ≠ 0) ∧ d ≤ ∑ i, (M i (σ i)).natDegree := by
  rw [row_formula,finsetSum_coeff] at hn
  obtain ⟨σ,_,hσ⟩ := exists_ne_zero_of_sum_ne_zero hn
  refine ⟨σ,?_,?_⟩
  · intro i hz
    have ht : (∏ k, M k (σ k)) = 0 := prod_eq_zero (mem_univ i) hz
    simp [ht] at hσ
  · apply le_trans _ (natDegree_prod_le univ (fun i => M i (σ i)))
    by_contra! hd
    apply hσ
    apply coeff_eq_zero_of_natDegree_lt
    apply lt_of_le_of_lt natDegree_mul_le
    rw [natDegree_intCast,zero_add]
    exact hd

/-- The selected order/output pairs cannot repeat. The input indices
are a permutation, even if the characteristic is two. -/
theorem distinct_pairs (M : A → R → I → F[X]) (a : I → A) (c : I → R → F)
    (d : ℕ) (hn : (mix (fun i => M (a i)) c).det.coeff d ≠ 0) :
    ∃ (r : I → R) (σ : Equiv.Perm I), Function.Injective (fun i => (a i,r i)) ∧
      (∀ i, M (a i) (r i) (σ i) ≠ 0) ∧ d ≤ ∑ i, (M (a i) (r i) (σ i)).natDegree := by
  obtain ⟨r,hr⟩ := choose_rows _ _ _ hn
  obtain ⟨σ,hs,hd⟩ := choose_columns _ _ hr
  refine ⟨r,σ,?_,hs,hd⟩
  intro i j hij
  by_contra hne
  have he : (Matrix.of fun i k => M (a i) (r i) k).det = 0 := by
    apply Matrix.det_zero_of_row_eq hne
    change M (a i) (r i) = M (a j) (r j)
    rw [(Prod.mk.inj hij).1,(Prod.mk.inj hij).2]
  rw [he] at hr
  simp at hr

/-- A finite version of the dual bound. Only the output charge has to
be nonnegative. Centered input charges may cancel in the full sum. -/
theorem dual [Fintype A] (M : A → R → I → F[X]) (a : I → A) (c : I → R → F)
    (base : A → ℝ) (input : I → ℝ) (output : A × R → ℝ)
    (pos : ∀ p, 0 ≤ output p)
    (cost : ∀ l r k, M l r k ≠ 0 →
      ((M l r k).natDegree : ℝ) ≤ base l + input k + output (l,r))
    (d : ℕ) (hn : (mix (fun i => M (a i)) c).det.coeff d ≠ 0) :
    (d : ℝ) ≤ (∑ i, base (a i)) + (∑ k, input k) + ∑ p, output p := by
  classical
  obtain ⟨r,σ,hi,hz,hd⟩ := distinct_pairs M a c d hn
  have hout : (∑ i, output (a i,r i)) ≤ ∑ p, output p := by
    rw [← sum_image (f:=output) hi.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ => pos p
  calc
    _ ≤ ∑ i, ((M (a i) (r i) (σ i)).natDegree : ℝ) := by exact_mod_cast hd
    _ ≤ ∑ i, (base (a i) + input (σ i) + output (a i,r i)) :=
      sum_le_sum fun i _ => cost _ _ _ (hz i)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp σ input]
      exact add_le_add le_rfl hout

end
end DEPIR.Alternating
