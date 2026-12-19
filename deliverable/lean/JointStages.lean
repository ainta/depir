import Adapted
import WeightRank

/-! From local error-matrix ranks to exact recovery on one common
table space. T is an arbitrary prior constraint, e.g. the degree cap.
The operator rows can be selected after the table space is fixed. -/
open Module Finset
namespace DEPIR.Stage
noncomputable section

variable {I Y J F : Type*} [Fintype I] [DecidableEq I] [Fintype Y] [Fintype J] [Field F]

def budget {L : ℕ} (E : J → Fin L → Matrix Y Y F) (m M : ℕ) (a : J) (l : ℕ) :=
  if hl : l < L then
     (m + M * ((E a ⟨l, hl⟩).rank * m)) / (M * Fintype.card Y)
  else 0

omit [Fintype J] in
lemma budget_excess [Nonempty Y] {L m M l k : ℕ} (E : J → Fin L → Matrix Y Y F)
    (hM : 0 < M) {a : J} (hl : l < L) (hk : budget E m M a l < k) :
    excess m (Fintype.card Y) (E a ⟨l,hl⟩).rank M k := by
  rw [budget,dif_pos hl,Nat.div_lt_iff_lt_mul (Nat.mul_pos hM Fintype.card_pos)] at hk
  unfold excess
  rw [← Nat.mul_assoc M (Fintype.card Y), Nat.mul_comm _ k]
  exact hk.le

theorem common_space [Nonempty Y] {L M : ℕ} (E : J → Fin L → Matrix Y Y F)
    (hM : 0 < M) (T : Submodule F ((I → Y) → F)) :
    ∃ W : Submodule F ((I → Y) → F), W ≤ T ∧
      (finrank F T - finrank F W) * Fintype.card I ≤
        Fintype.card J * L * (Fintype.card (I → Y) * (M * Fintype.card Y)^2) ∧
      ∀ A ∈ W, ∀ (S : I → ℕ → Y → F) (hit : J → I → Prop)
         (inside : I → ℕ → Y → Prop),
        (∀ i y, S i 0 y = 0) →
        (∀ (a : J) i, hit a i → ∀ l : Fin L, ∃ x : Y, ∀ y,
          S i (L+1) y - S i (l.val+1) y = E a l x y) →
        (∀ (a : J) i, hit a i → ∀ l < L, ∀ d ≤ l, ∀ y,
          diff S i d y ≠ 0 → inside i l y) →
        let B := budget E (Fintype.card I) M
        (∑ y ∈ readLimits hit B inside L, A y * charge (diff S) (limits hit B) L y)
          = contract A (fun i => S i (L+1)) := by
  let U (p : J × Fin L) := Submodule.span F (Set.range (E p.1 p.2).row)
  obtain ⟨W, hW, hw⟩ := joint I U M
  refine ⟨W ⊓ T, inf_le_right, ?_, ?_⟩
  · rw [Fintype.card_prod,Fintype.card_fin] at hW
    apply le_trans _ hW
    apply Nat.mul_le_mul_right
    have h := Submodule.finrank_sup_add_finrank_inf_eq W T
    have hs := (W ⊔ T : Submodule F ((I → Y) → F)).finrank_le
    rw [finrank_pi] at hs
    omega
  intro A hA S hit inside h0 he hs
  apply capped A S hit _ L inside h0 _ hs
  intro a l hl s hb hhit w hrow
  apply hw A (Submodule.mem_inf.mp hA).1 (a,⟨l,hl⟩) s
  · unfold U
    rw [← Matrix.rank_eq_finrank_span_row]
    exact budget_excess E hM hl hb
  intro i hi
  obtain ⟨x,hx⟩ := he a i (hhit i hi) ⟨l,hl⟩
  apply Submodule.subset_span
  exact ⟨x,funext fun y => ((hrow i hi y).trans (hx y)).symm⟩

end
end DEPIR.Stage
