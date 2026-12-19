import EvalMatrix

/-! Tensor interpolation for a lower set. The hypotheses are local matrix
identities and the zero patterns of triangular factors. No inverse of a
large selected matrix is postulated. The returned inverse acts by two
separately restricted tensor maps. -/
open Finset Matrix
namespace DEPIR.Downset
variable {F A I : Type*} [Field F] [Fintype A] [DecidableEq A]
  [Fintype I] [DecidableEq I]

def tensor (I : Type*) [Fintype I] (M : Matrix A A F) : Matrix (I → A) (I → A) F :=
  Matrix.of fun i j => ∏ k, M (i k) (j k)

omit [DecidableEq A] in
theorem tensor_mul (L U : Matrix A A F) :
    tensor I (L*U) = tensor I L * tensor I U := by
  ext i j
  rw [Matrix.mul_apply]
  change (∏ k, (L*U) (i k) (j k)) = ∑ t : I → A, (∏ k, L (i k) (t k)) * ∏ k, U (t k) (j k)
  simp only [Matrix.mul_apply,← prod_mul_distrib]
  exact prod_of_sums (fun k a => L (i k) a * U a (j k))

omit [Fintype A] [DecidableEq I] in
theorem tensor_one : tensor I (1 : Matrix A A F) = 1 := by
  ext i j
  rw [Matrix.one_apply]
  change (∏ k, (1 : Matrix A A F) (i k) (j k)) = _
  split
  · next h => subst j; simp
  · next h =>
    obtain ⟨k,hk⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ k) (by simp [hk])

def part (S : Finset (I → A)) (M : Matrix A A F) : Matrix (↥S) (↥S) F :=
  (tensor I M).submatrix Subtype.val Subtype.val

variable [Preorder A]

omit [DecidableEq A] in
/-- Restriction commutes with a product if one factor keeps every
contributing intermediate index inside the selected order ideal. -/
theorem part_mul (S : Finset (I → A)) (hS : IsLowerSet (S : Set (I → A)))
    (L U : Matrix A A F)
    (ht : (∀ i j, L i j ≠ 0 → j ≤ i) ∨ (∀ i j, U i j ≠ 0 → i ≤ j)) :
    part S (L*U) = part S L * part S U := by
  ext i j
  unfold part
  rw [tensor_mul,Matrix.submatrix_apply,Matrix.mul_apply,Matrix.mul_apply]
  let f := fun t => tensor I L i.val t * tensor I U t j.val
  change (∑ t, f t) = ∑ t : S, f t.val
  rw [← Finset.sum_subtype S (p:=fun t => t ∈ S) (fun _ => Iff.rfl) f]
  symm
  apply sum_subset (subset_univ S)
  intro t _ h
  by_contra hn
  apply h
  rcases ht with hL | hU
  · apply hS _ i.property
    intro k
    apply hL
    intro hz
    apply hn
    exact mul_eq_zero.mpr (Or.inl (prod_eq_zero (mem_univ k) hz))
  · apply hS _ j.property
    intro k
    apply hU
    intro hz
    apply hn
    exact mul_eq_zero.mpr (Or.inr (prod_eq_zero (mem_univ k) hz))

/-- The explicit interpolation formula with local LU factors. -/
theorem interpolate (S : Finset (I → A)) (hS : IsLowerSet (S : Set (I → A)))
    (L U L' U' : Matrix A A F) (hl : ∀ i j, L i j ≠ 0 → j ≤ i)
    (hu : ∀ i j, U' i j ≠ 0 → i ≤ j) (hi : L * L' = 1) (hj : U * U' = 1)
    (data : (↥S) → F) :
    (part S (L * U)) *ᵥ (part S U' *ᵥ (part S L' *ᵥ data)) = data := by
  have ho : part S (1 : Matrix A A F) = 1 := by
    rw [part,tensor_one]
    exact Matrix.submatrix_one _ Subtype.val_injective
  rw [part_mul S hS L U (.inl hl), mulVec_mulVec, Matrix.mul_assoc,
    ← part_mul S hS U U' (.inr hu),hj,ho,Matrix.mul_one,
    mulVec_mulVec,← part_mul S hS L L' (.inl hl),hi,ho,Matrix.one_mulVec]

end DEPIR.Downset
