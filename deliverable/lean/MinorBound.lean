import Determinant

/-! Appendix B. If every square minor of the polynomial matrix has
degree at most K, adding constant rows and mixing the variable rows
with constant coefficients preserves that bound. -/
namespace DEPIR.Alternating
open Polynomial Matrix Finset
noncomputable section

variable {R I F : Type*} [Field F]

def MinorCap (M : R → I → F[X]) (K : ℕ) : Prop :=
  ∀ n (r : Fin n → R) (k : Fin n → I), Function.Injective r → Function.Injective k →
    (Matrix.of fun i j => M (r i) (k j)).det.natDegree ≤ K

theorem all_rows {M : R → I → F[X]} {K : ℕ} (hm : MinorCap M K)
    (n : ℕ) (k : Fin n → I) (hk : Function.Injective k)
    (B : Matrix (Fin n) (Fin n) F[X])
    (hb : ∀ i, ∃ r, ∀ j, B i j = M r (k j)) : B.det.natDegree ≤ K := by
  choose r hr using hb
  have he : B = Matrix.of fun i j => M (r i) (k j) := Matrix.ext hr
  by_cases h : Function.Injective r
  · rw [he]
    exact hm n r k h hk
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,hij,hne⟩ := h
  have hz : B.det = 0 := by
    apply Matrix.det_zero_of_row_eq hne
    funext l
    rw [hr i l,hr j l,hij]
  rw [hz,natDegree_zero]
  exact Nat.zero_le _

theorem with_constants {M : R → I → F[X]} {K : ℕ} (hm : MinorCap M K)
    (n : ℕ) (k : Fin n → I) (hk : Function.Injective k)
    (B : Matrix (Fin n) (Fin n) F[X])
    (hb : ∀ i, (∀ j, (B i j).natDegree = 0) ∨ (∃ r, ∀ j, B i j = M r (k j))) :
    B.det.natDegree ≤ K := by
  induction n with
  | zero =>
    apply all_rows hm _ k hk B
    exact fun i => Fin.elim0 i
  | succ n ih =>
    by_cases h : ∀ i, ∃ r, ∀ j, B i j = M r (k j)
    · exact all_rows hm _ k hk B h
    obtain ⟨i,hi⟩ := not_forall.mp h
    have hc := (hb i).resolve_right hi
    rw [det_succ_row B i]
    apply natDegree_sum_le_of_forall_le
    intro j _
    have hu : (B.submatrix i.succAbove j.succAbove).det.natDegree ≤ K := by
      apply ih (k ∘ j.succAbove) (hk.comp Fin.succAbove_right_injective)
      intro l
      rcases hb (i.succAbove l) with h0 | ⟨r,hr⟩
      · exact Or.inl fun m => h0 _
      exact Or.inr ⟨r,fun m => hr _⟩
    apply natDegree_mul_le.trans
    apply le_trans (Nat.add_le_add natDegree_mul_le hu)
    simp [hc]

/-- For each position, its candidates are either constant rows or actual
rows of M. The weights c are arbitrary constants. -/
theorem mixed_minor [Fintype R] {M : R → I → F[X]} {K : ℕ} (hm : MinorCap M K)
    (n : ℕ) (k : Fin n → I) (hk : Function.Injective k)
    (D : Fin n → R → Fin n → F[X]) (c : Fin n → R → F)
    (hd : ∀ i r, (∀ j, (D i r j).natDegree = 0) ∨ (∀ j, D i r j = M r (k j))) :
    (mix D c).det.natDegree ≤ K := by
  rw [expansion]
  apply natDegree_sum_le_of_forall_le
  intro r _
  rw [← map_prod]
  apply (natDegree_C_mul_le _ _).trans
  apply with_constants hm n k hk
  intro i
  exact (hd i (r i)).imp_right fun h => ⟨r i,h⟩

end
end DEPIR.Alternating
