import MultiCost

/-! Counting with integer masses. Each stage contributes at most
one unit of normalized mass, even for overlapping offset sets. -/
open Finset
namespace DEPIR.Multi
noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  {q t L : ℕ} [NeZero q] (G : Form q t L F)

def mass (z y : F) :=
  1 + (if y=z then 2^price t L else 0) +
    ∑ l : Fin L, if y-z ∈ (G l).Y then 2^(price t L-price t l.val) else 0

omit [Fintype F] in
theorem pay (z y : F) : 2^price t L ≤ mass G z y * 2^cost G z y := by
  classical
  by_cases h : y = z
  · have hm : 2^price t L ≤ mass G z y := by rw [mass,if_pos h]; omega
    exact hm.trans (Nat.le_mul_of_pos_right _ (by positivity))
  by_cases he : ∃ j : ℕ, j < L ∧ inside G z j y
  · let k := Nat.find he
    have hk : k < L ∧ inside G z k y := Nat.find_spec he
    obtain ⟨l,hl,hy⟩ := hk.2.resolve_left h
    have hc : price t l.val ≤ cost G z y := by
      apply pay_until G z y _ l.isLt.le
      intro j hj hi
      exact Nat.find_min he (show j < k from lt_of_lt_of_le hj hl)
        ⟨lt_of_lt_of_le hj l.isLt.le,hi⟩
    have hm : 2^(price t L-price t l.val) ≤ mass G z y := by
      rw [mass]
      apply le_trans _ (Nat.le_add_left _ _)
      apply le_trans _ (single_le_sum (fun i _ => Nat.zero_le _) (mem_univ l))
      rw [if_pos hy]
    apply le_trans _ (Nat.mul_le_mul hm (Nat.pow_le_pow_right (by decide : 0 < 2) hc))
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hc := pay_until G z y L le_rfl (fun j hj hi => he ⟨j,hj,hi⟩)
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hc).trans
    (Nat.le_mul_of_pos_left _ (by unfold mass; omega))

theorem small_mass (ht : t = 2^L) (hq : Fintype.card F = size t) (z : F) :
    ∑ y, mass G z y ≤ 2^price t L * 2^(2*t) := by
  let W := 2^price t L
  have hqW : Fintype.card F ≤ W := by
    rw [hq]
    unfold W size price width
    apply Nat.pow_le_pow_right (by decide)
    rw [← ht,sq,← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have h (l : Fin L) :
      (∑ y, if y-z ∈ (G l).Y then 2^(price t L-price t l.val) else 0) ≤ W := by
    rw [← Equiv.sum_comp (Equiv.addLeft z)
      (fun y => if y-z ∈ (G l).Y then 2^(price t L-price t l.val) else 0)]
    simp only [Equiv.coe_addLeft,add_sub_cancel_left]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul]
    apply (Nat.mul_le_mul_right _ (G l).small).trans
    have hp : price t l.val ≤ price t L :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) l.isLt.le)
    rw [← pow_add, Nat.add_sub_of_le hp]
  unfold mass
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one,
    sum_ite_eq',if_pos (mem_univ _),sum_comm]
  apply (Nat.add_le_add (Nat.add_le_add_right hqW _) (sum_le_sum fun l _ => h l)).trans
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  change W + W + L * W ≤ W * _
  have hL : L+2 ≤ 2^(2*t) := by
    have h1 : L < t := ht.symm ▸ Nat.lt_two_pow_self
    have h2 : 2*t < 2^(2*t) := Nat.lt_two_pow_self
    omega
  apply le_trans _ (Nat.mul_le_mul_left W hL)
  exact le_of_eq (by ring)

end
end DEPIR.Multi

