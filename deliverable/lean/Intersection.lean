import StageLimits
import Encoding
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Simultaneous restrictions on a table, with different local row
systems in different constraints. There is no common-basis assumption.
The codimension is bounded by the sum of the numbers of excluded row
words, which are small by a finite variance estimate. -/

open Finset Module
namespace DEPIR.Stage
noncomputable section

variable {I Y J F : Type*} [Fintype I] [DecidableEq I] [Fintype Y] [Fintype J] [Field F]

def checks (I : Type*) [Fintype I] [DecidableEq I]
    (g : J → Y → ℤ) (a : J) : Finset (I → Y) :=
  univ.filter fun k => (Fintype.card I : ℤ) ≤ ∑ i, g a (k i)

def tests (I : Type*) [Fintype I] [DecidableEq I] (g : J → Y → ℤ)
    (v : J → Y → Y → F) :
    ((I → Y) → F) →ₗ[F] ((Σ a, ↥(checks I g a)) → F) where
  toFun A p := contract A fun i => v p.1 (p.2.val i)
  map_add' A B := by
    ext p
    simp only [Pi.add_apply,contract,add_mul,sum_add_distrib]
  map_smul' c A := by
    ext p
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,contract,mul_assoc,mul_sum]

def space (I : Type*) [Fintype I] [DecidableEq I] (g : J → Y → ℤ)
    (v : J → Y → Y → F) := LinearMap.ker (tests I g v)

theorem dimension (I : Type*) [Fintype I] [DecidableEq I]
    (g : J → Y → ℤ) (v : J → Y → Y → F) :
    Fintype.card (I → Y) - finrank F (space I g v) ≤ ∑ a, (checks I g a).card := by
  have h := (tests I g v).finrank_range_add_finrank_ker
  rw [finrank_pi] at h
  have he := (tests I g v).range.finrank_le
  rw [finrank_pi,Fintype.card_sigma] at he
  simp_rw [Fintype.card_coe] at he
  unfold space
  omega

theorem density [Nonempty Y] (I : Type*) [Fintype I] [DecidableEq I]
    (g : J → Y → ℤ) (v : J → Y → Y → F) (C : ℤ)
    (hzero : ∀ a, ∑ y, g a y = 0) (hC : ∀ a y, g a y ^ 2 ≤ C) :
    ((Fintype.card (I → Y) - finrank F (space I g v) : ℕ) : ℤ) * Fintype.card I ≤
      (Fintype.card J : ℤ) * ((Fintype.card (I → Y) : ℤ) * C) := by
  calc
    _ ≤ (↑(∑ a, (checks I g a).card) : ℤ) * Fintype.card I := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast dimension I g v) (Nat.cast_nonneg _)
    _ = ∑ a, ((checks I g a).card : ℤ) * Fintype.card I := by
      rw [Nat.cast_sum,sum_mul]
    _ ≤ ∑ _a : J, ((Fintype.card (I → Y) : ℤ) * C) := by
      apply sum_le_sum
      intro a _
      exact DEPIR.tail I (hzero a) (hC a) _ (fun k hk => (mem_filter.mp hk).2)
    _ = _ := by simp

omit [Fintype J] in
/-- In any one row basis the constraint already kills its entire
forbidden span, even if the tensor product rows are linear combinations. -/
theorem kills {g : J → Y → ℤ} {v : J → Y → Y → F}
    {A : (I → Y) → F} (hA : A ∈ space I g v) (a : J)
    (w c : I → Y → F) (he : ∀ i y, w i y = ∑ k, c i k * v a k y)
    (hbad : ∀ k : I → Y, (∀ i, c i (k i) ≠ 0) →
      (Fintype.card I : ℤ) ≤ ∑ i, g a (k i)) :
    contract A w = 0 := by
  have hh : tests I g v A = 0 := LinearMap.mem_ker.mp hA
  have h (y : I → Y) : (∏ i, w i (y i)) =
      ∑ k : I → Y, ∏ i, (c i (k i) * v a (k i) (y i)) := by
    rw [← prod_of_sums (fun i k => c i k * v a k (y i))]
    exact prod_congr rfl (fun i _ => he i _)
  unfold contract
  simp_rw [h,mul_sum,prod_mul_distrib]
  rw [sum_comm]
  apply sum_eq_zero
  intro k _
  by_cases ha : ∀ i, c i (k i) ≠ 0
  · have hk : k ∈ checks I g a := mem_filter.mpr ⟨mem_univ _,hbad k ha⟩
    have hz : contract A (fun i => v a (k i)) = 0 := congrFun hh ⟨a,⟨k,hk⟩⟩
    have hv (y : I → Y) : A y * ((∏ i, c i (k i)) * ∏ i, v a (k i) (y i)) =
        (∏ i, c i (k i)) * (A y * ∏ i, v a (k i) (y i)) := by ring
    simp_rw [hv, ← mul_sum]
    exact mul_eq_zero_of_right _ hz
  obtain ⟨i,hi⟩ := not_forall.mp ha
  have heq := not_ne_iff.mp hi
  have hp : ∏ j, c j (k j) = 0 := prod_eq_zero (mem_univ i) heq
  simp [hp]

end
end DEPIR.Stage

