import Exponent

/-! A completely finite counting bound for the selected monomial set.
The proof uses the second moment. The paper also gives an exponential
concentration bound, which is not needed for this certificate. -/

open Finset
namespace DEPIR
noncomputable section

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]

lemma cross_term {g : K → ℤ} (hg : ∑ a, g a = 0) {i j : I} (hij : i ≠ j) :
    ∑ k : I → K, g (k i) * g (k j) = 0 := by
  let h := fun l a => (if i = l then g a else 1) * (if j = l then g a else 1)
  have hh (k : I → K) : (∏ l, h l (k l)) = g (k i) * g (k j) := by
    simp only [h, prod_mul_distrib, Fintype.prod_ite_eq]
  simp_rw [← hh]
  rw [← prod_of_sums h]
  apply prod_eq_zero (mem_univ i)
  simp [h, Ne.symm hij, hg]

theorem variance (I : Type*) [Fintype I] [DecidableEq I]
    {g : K → ℤ} (hg : ∑ a, g a = 0) {C : ℤ} (hC : ∀ a, g a ^ 2 ≤ C) :
    ∑ k : I → K, (∑ i, g (k i))^2 ≤
      (Fintype.card I : ℤ) * ((Fintype.card (I → K) : ℤ) * C) := by
  simp_rw [pow_two, sum_mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _i : I, ((Fintype.card (I → K) : ℤ) * C) := by
      apply sum_le_sum
      intro i _
      rw [sum_comm, sum_eq_single i]
      · calc
          _ ≤ ∑ _k : I → K, C := sum_le_sum fun k _ => by rw [← pow_two]; exact hC _
          _ = _ := by simp
      · intro j _ hj
        exact cross_term hg (Ne.symm hj)
      simp
    _ = _ := by simp

theorem tail [Nonempty K] (I : Type*) [Fintype I] [DecidableEq I]
    {g : K → ℤ} (hg : ∑ a, g a = 0) {C : ℤ} (hC : ∀ a, g a ^ 2 ≤ C)
    (T : Finset (I → K)) (ht : ∀ k ∈ T, (Fintype.card I : ℤ) ≤ ∑ i, g (k i)) :
    (T.card : ℤ) * (Fintype.card I : ℤ) ≤ (Fintype.card (I → K) : ℤ) * C := by
  by_cases hm : Fintype.card I = 0
  · obtain ⟨k⟩ := (inferInstance : Nonempty K)
    have hn : 0 ≤ C := (sq_nonneg (g k)).trans (hC k)
    rw [hm, Nat.cast_zero, mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hn
  have hp : 0 < (Fintype.card I : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = ∑ _ ∈ T, (Fintype.card I : ℤ)^2 := by simp; ring
    _ ≤ ∑ k ∈ T, (∑ i, g (k i))^2 := by
      exact sum_le_sum fun k hk => pow_le_pow_left₀ hp.le (ht k hk) 2
    _ ≤ ∑ k : I → K, (∑ i, g (k i))^2 := by
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := variance I hg hC

namespace Example14

variable (F : Type*) [Field F]

def expOK (I : Type*) [Fintype I] : Finset (I → ZMod 16383) := by
  classical
  exact univ.filter fun k =>
    (∑ i, (k i).val) ≤ 8192 * Fintype.card I ∧
    ones ((split F).bad ∘ k) ≤ 1001 * Fintype.card I / 4000

def excess (a : ZMod 16383) : ℤ := (a.val:ℤ) - 8191

lemma excess_center : ∑ a, excess a = 0 := by
  have hn : (∑ a : ZMod 16383, a.val) = 16383 * 8191 := by
    change (∑ a : Fin 16383, a.val) = _
    rw [Fin.sum_univ_eq_sum_range (fun n => n), sum_range_id]
  rw [show excess = fun a => (a.val:ℤ) - 8191 from rfl, sum_sub_distrib, ← Nat.cast_sum, hn]
  simp [ZMod.card]

def errs : ℕ := (univ.filter fun k : ZMod 16383 => (split F).bad k = true).card

def badExcess (a : ZMod 16383) : ℤ :=
  (16383:ℤ) * ((split F).bad a).toNat - errs F

lemma bad_center : ∑ a, badExcess F a = 0 := by
  have h : ∑ a, ((split F).bad a).toNat = errs F := by
    rw [errs, card_filter]
    apply sum_congr rfl
    intro a _
    cases (split F).bad a <;> simp
  simp only [badExcess, sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, h,
    sum_const, card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, sub_self]

/-- m times the number of omitted words is at most a constant times the
size of the entire Cartesian product. -/
theorem rate (I : Type*) [Fintype I] [DecidableEq I] :
    (16383^Fintype.card I - (expOK F I).card) * Fintype.card I ≤
      2 * 16383^2 * 16383^Fintype.card I := by
  classical
  let m := Fintype.card I
  let U : Finset (I → ZMod 16383) := univ.filter fun k => 8192*m < (∑ i, (k i).val)
  let V : Finset (I → ZMod 16383) := univ.filter fun k =>
    1001*m / 4000 < ones ((split F).bad ∘ k)
  have ht : ∀ a, excess a ^ 2 ≤ (16383:ℤ)^2 := by
    intro a
    have ha := a.val_lt
    unfold excess
    nlinarith [show (a.val:ℤ) ≤ 16382 by omega, show (0:ℤ) ≤ a.val by omega]
  have hb : ∀ a, badExcess F a ^ 2 ≤ (16383:ℤ)^2 := by
    intro a
    have hh : errs F ≤ 4096 := error_count F
    have hr : -16383 ≤ badExcess F a ∧ badExcess F a ≤ 16383 := by
      unfold badExcess
      have h1 : ((split F).bad a).toNat ≤ 1 := by cases (split F).bad a <;> decide
      omega
    nlinarith
  have hU := tail I excess_center ht U (by
    intro k hk
    have h : 8192*m < (∑ i, (k i).val) := (mem_filter.mp hk).2
    simp only [excess, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← Nat.cast_sum]
    unfold m at h
    omega)
  have hV := tail I (bad_center F) hb V (by
    intro k hk
    have h : 1001*m / 4000 < ones ((split F).bad ∘ k) := (mem_filter.mp hk).2
    have hh : (errs F : ℤ) ≤ 4096 := by exact_mod_cast (show errs F ≤ 4096 from error_count F)
    have hhm := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (Fintype.card I) (α:=ℤ))
    simp only [badExcess, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum,
      ← Nat.cast_sum]
    unfold m ones at h
    simp only [Function.comp_apply] at h
    omega)
  have hn : 16383^Fintype.card I - (expOK F I).card ≤ U.card + V.card := by
    apply Nat.sub_le_iff_le_add.mpr
    have sub : (univ : Finset (I → ZMod 16383)) ⊆ (U ∪ V) ∪ expOK F I := by
      intro k _
      simp only [mem_union, expOK, U, V, mem_filter, mem_univ, true_and, m]
      omega
    have h := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le U V) le_rfl))
    simpa only [card_univ, Fintype.card_fun, ZMod.card] using h
  apply le_trans (Nat.mul_le_mul_right _ hn)
  have h : (U.card + V.card : ℤ) * (Fintype.card I : ℤ) ≤
      2 * (16383:ℤ)^2 * 16383^Fintype.card I := by
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat] at hU hV
    linarith
  exact_mod_cast h

end Example14
end
end DEPIR
