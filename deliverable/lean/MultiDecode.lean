import MultiWeights

/-! The total order bounds the number of large local orders.
All other positions that survive a stage must fit its common row cap. -/
open Finset Polynomial
namespace DEPIR.Multi
noncomputable section

variable {F I : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]
  {q t L : ℕ} [NeZero q] (G : Form q t L F) (hq : Fintype.card F = q)

omit [DecidableEq I] in
lemma many_small (a : I → ℕ) (ha : (∑ i, a i) ≤ Fintype.card I)
    (l : ℕ) (s : Finset I) (hs : caps I () l < s.card) :
    2*Fintype.card I < 4^l * (s.filter fun i => a i ≤ 4^l).card := by
  have hb : 4^l * (s.filter fun i => ¬ a i ≤ 4^l).card ≤ Fintype.card I := by
    rw [mul_comm,← smul_eq_mul,← sum_const]
    apply le_trans _ ha
    apply le_trans _ (sum_le_sum_of_subset (f:=a)
      (subset_univ (s.filter fun i => ¬ a i ≤ 4^l)))
    apply sum_le_sum
    intro i hi
    exact (not_le.mp (show ¬a i ≤ 4^l from (mem_filter.mp hi).2)).le
  have he := card_filter_add_card_filter_not (s:=s) (fun i => a i ≤ 4^l)
  rw [caps, Nat.div_lt_iff_lt_mul (by positivity),mul_comm s.card,← he,mul_add] at hs
  omega

def charges (x : I → F) (a : I → ℕ) :=
  Stage.charge (Stage.diff (approx G hq x a))
    (Stage.limits (allHits I) (caps I)) L

theorem recover (A : (I → ZMod q) → F) (hA : valid G A)
    (x : I → F) (a : I → ℕ) (ha : (∑ i, a i) ≤ Fintype.card I) :
    (∑ y ∈ addr G x, Single.table q F I A y * charges G hq x a y) =
    ∑ k, A k * ∏ i, Single.deriv q (a i) (x i) (k i) := by
  have hz : Stage.annihilates (Single.table q F I A) (approx G hq x a)
      (allHits I) (caps I) L := by
    intro _ l hl s hs _ v hv
    rw [evaluate]
    apply hA ⟨l,hl⟩ _ (many_small a ha l s hs)
    intro i hi
    obtain ⟨hsi,hli⟩ := mem_filter.mp hi
    exact residual G hq x a i ⟨l,hl⟩ hli (v i) (hv i hsi)
  unfold addr charges
  rw [Stage.capped _ _ _ _ _ _ (fun _ _ => rfl) hz
    (fun _ i _ _ hl _ hd y => supports G hq x a i hl hd y),evaluate]
  unfold Stage.contract rowAct
  simp_rw [approx_end,Single.dense_spec]

def coeff (x r : I → F) (j : ℕ) (T : (I → F) → F) : F :=
  ∑ a ∈ orders I q 1 j,
    (∑ y ∈ addr G x, T y * charges G hq x a y) * ∏ i, (r i)^(a i)

theorem coeff_correct (A : (I → ZMod q) → F) (hA : valid G A) (u r : I → F)
    (z : F) {j : ℕ} (hj : j ≤ Fintype.card I) :
    coeff G hq (atNode u r z) r j (Single.table q F I A) =
      (taylor z (along 1 u r univ A)).coeff j := by
  rw [coeff, expansion]
  apply sum_congr rfl
  intro a ha
  have hs : (∑ i, a i) ≤ Fintype.card I := (mem_filter.mp ha).2 ▸ hj
  rw [recover G hq A hA _ a hs,sum_mul]
  apply sum_congr rfl
  intro k _
  rw [mul_assoc,← prod_mul_distrib]
  simp only [Single.deriv,jet,one_mul]

end
end DEPIR.Multi

