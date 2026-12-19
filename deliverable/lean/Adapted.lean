import Intersection

/-! A single high-rate table space annihilates all products with too
many factors in any one of the prescribed row subspaces. Each budget
depends on that subspace's dimension, without any nesting hypothesis. -/

open Finset Module
namespace DEPIR.Stage
noncomputable section
open scoped Classical

variable {I Y J F : Type*} [Fintype I] [DecidableEq I] [Fintype Y] [Fintype J] [Field F]

theorem adapted (U : Submodule F (Y → F)) :
    ∃ (v : Y → Y → F) (p : Y → ℤ), (∑ k, p k) = finrank F U ∧
    (∀ k, 0 ≤ p k ∧ p k ≤ 1) ∧
    ∀ w : Y → F, ∃ c : Y → F, (∀ y, w y = ∑ k, c k * v k y) ∧
      (w ∈ U → ∀ k, c k ≠ 0 → p k = 1) := by
  obtain ⟨V, h⟩ := U.exists_isCompl
  let E := U.prodEquivOfIsCompl V h
  let b := ((finBasis F U).prod (finBasis F V)).map E
  let e : Y ≃ Fin (finrank F U) ⊕ Fin (finrank F V) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
        Submodule.finrank_add_eq_of_isCompl h, finrank_pi])
  let flag : Fin (finrank F U) ⊕ Fin (finrank F V) → ℤ := Sum.elim (fun _ => 1) (fun _ => 0)
  refine ⟨fun k => b (e k), fun k => flag (e k), ?_, ?_, ?_⟩
  · rw [e.sum_comp flag, Fintype.sum_sum_type]
    simp [flag]
  · intro k
    cases hk : e k <;> simp [flag, hk]
  intro w
  refine ⟨fun k => b.repr w (e k), ?_, ?_⟩
  · intro y
    rw [e.sum_comp (fun i => b.repr w i * b i y)]
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun (b.sum_repr w).symm y
  intro hw k
  have he : E.symm w = (⟨w,hw⟩,0) := by
    apply E.injective
    rw [E.apply_symm_apply]
    change w = w + 0
    rw [add_zero]
  cases hk : e k with
  | inl i => simp [flag,hk]
  | inr i => simp [b, Basis.map_repr, he, hk]


/-- Excess beyond the natural rank fraction, with slack 1/(M·|Y|).
The integer comparison also handles zero sizes without division. -/
def excess (m q r M k : ℕ) : Prop := m + M * (r*m) ≤ M * (q*k)

theorem joint [Nonempty Y] (I : Type*) [Fintype I] [DecidableEq I]
    (U : J → Submodule F (Y → F)) (M : ℕ) :
    ∃ W : Submodule F ((I → Y) → F),
      (Fintype.card (I → Y) - finrank F W) * Fintype.card I ≤
        Fintype.card J * (Fintype.card (I → Y) * (M * Fintype.card Y)^2) ∧
      ∀ A ∈ W, ∀ (a : J) (s : Finset I),
        excess (Fintype.card I) (Fintype.card Y) (finrank F (U a)) M s.card →
        ∀ w : I → Y → F, (∀ i ∈ s, w i ∈ U a) → contract A w = 0 := by
  choose v p hsum hp hadd using fun a => adapted (U a)
  let q := Fintype.card Y
  let r (a : J) := finrank F (U a)
  let g : J → Y → ℤ := fun a k => M * ((q : ℤ) * p a k - r a)
  have hg (a : J) : ∑ k, g a k = 0 := by
    unfold g
    rw [← mul_sum, sum_sub_distrib, ← mul_sum, hsum, sum_const, card_univ, nsmul_eq_mul]
    simp [q,r]
  have hC (a : J) (k : Y) : g a k ^ 2 ≤ ((M : ℤ) * q)^2 := by
    have hr : (r a : ℤ) ≤ q := by
      have he := (U a).finrank_le
      rw [finrank_pi] at he
      exact_mod_cast he
    have h1 := mul_nonneg (Int.natCast_nonneg q) (hp a k).1
    have h2 := mul_le_mul_of_nonneg_left (hp a k).2 (Int.natCast_nonneg q)
    have habs : - (q : ℤ) ≤ q * p a k - r a ∧ q * p a k - r a ≤ q := by omega
    unfold g
    rw [mul_pow,mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    nlinarith [habs.1, habs.2]
  refine ⟨space I g v, ?_, ?_⟩
  · exact_mod_cast density I g v _ hg hC
  intro A hA a s hs w hw
  choose c hc hd using fun i => hadd a (w i)
  apply kills hA a w c hc
  intro k hk
  have hs' : (s.card : ℤ) ≤ ∑ i, p a (k i) := by
    calc
      _ = ∑ _i ∈ s, (1 : ℤ) := by simp
      _ = ∑ i ∈ s, p a (k i) :=
        sum_congr rfl (fun i hi => (hd i (hw i hi) (k i) (hk i)).symm)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (hp a _).1)
  unfold g
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  have hx : (Fintype.card I : ℤ) + M * ((r a : ℤ) * Fintype.card I) ≤
      M * ((q : ℤ) * s.card) := by
    unfold excess at hs
    exact_mod_cast hs
  have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs' (Int.natCast_nonneg q))
    (Int.natCast_nonneg M)
  linarith

end
end DEPIR.Stage
