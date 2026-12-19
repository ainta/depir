import Rate
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.StdBasis

/-! Every selected collection of monomials has an information set of the
same cardinality. This file proves existence and arbitrary surjectivity.
The constructive quasilinear interpolation algorithm is in the manuscript. -/
open Finset
namespace DEPIR.Cycle
noncomputable section
variable {I F Y : Type*} [Fintype I] [DecidableEq I] [Field F]
  [CommGroup Y] [Fintype Y] {N : ℕ} [NeZero N] (G : Cycle N Y F)

def row (S : Finset (I → ZMod N)) (y : I → Y) (k : S) : F :=
  ∏ i, G.ev (y i) (k.val i)

/-- A standard vector on the exponent set, as a combination of rows. -/
lemma synthesize (S : Finset (I → ZMod N)) (k : S) :
    (∑ y : I → Y, (∏ i, G.spectrum (fun a => if a = k.val i then 1 else 0) (y i)) •
        G.row S y) = Pi.basisFun F S k := by
  classical
  funext l
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, row]
  calc
    _ = ∏ i, (∑ d, G.ev d (l.val i) *
          G.spectrum (fun a => if a = k.val i then 1 else 0) d) := by
      rw [prod_of_sums]
      apply sum_congr rfl
      intro y _
      rw [prod_mul_distrib, mul_comm]
    _ = ∏ i, (if l.val i = k.val i then (1 : F) else 0) := by
      apply prod_congr rfl
      intro i _
      exact G.inversion _ _
    _ = _ := by
      by_cases h : l = k
      · subst l; simp
      obtain ⟨i, hi⟩ := Function.ne_iff.mp (fun h' : l.val = k.val => h (Subtype.ext h'))
      rw [prod_eq_zero (mem_univ i) (if_neg hi)]
      simp [h]

lemma span_rows (S : Finset (I → ZMod N)) :
    ⊤ ≤ Submodule.span F (Set.range (G.row S)) := by
  rw [← (Pi.basisFun F S).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  rw [← G.synthesize S k]
  apply Submodule.sum_mem
  intro y _
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))

/-- No coefficient restrictions on the payload. Every function from the
record indices into F is realized by the evaluations of some polynomial. -/
theorem information_set (S : Finset (I → ZMod N)) :
    ∃ v : Fin S.card → (I → Y), Function.Injective v ∧
      ∀ db : Fin S.card → F, ∃ c : (I → ZMod N) → F, ∀ i, grid G.ev S c (v i) = db i := by
  classical
  obtain ⟨κ, a, ha, hs, hi⟩ := exists_linearIndependent' F (G.row S)
  let B := Module.Basis.mk hi (hs.symm ▸ G.span_rows S)
  let _ := Fintype.ofInjective a ha
  have hc : Fintype.card κ = S.card := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_pi, Fintype.card_coe]
  let e : Fin S.card ≃ κ := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨a ∘ e, ha.comp e.injective, ?_⟩
  intro db
  let L : (S → F) →ₗ[F] F := B.constr F (db ∘ e.symm)
  let c := fun k => if h : k ∈ S then L (Pi.basisFun F S ⟨k,h⟩) else 0
  refine ⟨c, ?_⟩
  intro i
  have hL : L (G.row S (a (e i))) = db i := by
    have hb : B (e i) = G.row S (a (e i)) := by
      change Module.Basis.mk _ _ (e i) = _
      rw [Module.Basis.coe_mk]; rfl
    rw [← hb]
    exact (B.constr_basis F _ (e i)).trans (by simp)
  rw [← hL]
  change grid G.ev S c (a (e i)) = _
  conv_rhs => rw [← (Pi.basisFun F S).sum_repr (G.row S (a (e i)))]
  rw [map_sum, grid, ← sum_coe_sort]
  apply sum_congr rfl
  intro k _
  rw [map_smul, Pi.basisFun_repr, smul_eq_mul, mul_comm]
  simp only [c, k.property, dite_true, row]

end
end DEPIR.Cycle
