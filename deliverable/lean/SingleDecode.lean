import SingleWeights

/-! Part 5. The surviving tensor products, their support, and the
actual coefficients of the polynomial restricted to the query line.
The returned coefficient is defined only from the permitted reads. -/
open Finset Polynomial
namespace DEPIR.Single
noncomputable section

variable {F I : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Fintype I] [DecidableEq I] {q t : ℕ} [NeZero q]
  (G : Form q t F) (hq : Fintype.card F = q)

def addr (x : I → F) : Finset (I → F) :=
  univ.filter fun y => t * (∑ i, outside G (x i) (y i)) ≤ 14 * Fintype.card I

def charges (x : I → F) (a : I → ℕ) (y : I → F) :=
  weight (fun i => wgt G hq (a i) (x i)) (cap I t) y

theorem supported {x y : I → F} {a : I → ℕ} (ha : (∑ i, a i) ≤ Fintype.card I)
    (h : charges G hq x a y ≠ 0) : y ∈ addr G x := by
  unfold charges weight at h
  obtain ⟨b,hb,hp⟩ := exists_ne_zero_of_sum_ne_zero h
  have he := (mem_filter.mp hb).2
  have hm : t * ones b ≤ 13 * Fintype.card I :=
    (Nat.mul_le_mul_left _ he).trans (Nat.mul_div_le _ _)
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [mul_sum]
  calc
    _ ≤ ∑ i, (t * (b i).toNat + a i) := by
      apply sum_le_sum
      intro i hi
      exact local_cost G hq _ _ _ _ (fun hv => hp (prod_eq_zero hi hv))
    _ = t * ones b + ∑ i, a i := by rw [sum_add_distrib, ← mul_sum, ones]
    _ ≤ _ := by omega

omit [DecidableEq I] in
lemma bool_count (b : I → Bool) :
    (univ.filter (fun i => b i = true)).card = ones b := by
  unfold ones
  rw [card_filter]
  apply sum_congr rfl
  intro i _
  cases b i <;> rfl

theorem recover (A : (I → ZMod q) → F) (hA : valid G A)
    (x : I → F) (a : I → ℕ) (ha : (∑ i, a i) ≤ Fintype.card I) :
    (∑ y ∈ addr G x, table q F I A y * charges G hq x a y) =
    ∑ k, A k * ∏ i, deriv q (a i) (x i) (k i) := by
  have he : (∑ y ∈ addr G x, table q F I A y * charges G hq x a y) =
      ∑ y, table q F I A y * charges G hq x a y := by
    apply sum_subset (subset_univ _)
    intro y _ hy
    have hc : charges G hq x a y = 0 := not_ne_iff.mp
      (fun h => hy (supported G hq ha h))
    rw [hc,mul_zero]
  rw [he]
  let w := fun i => wgt G hq (a i) (x i)
  let r := fun (b : I → Bool) i => act G hq (a i) (x i) (b i)
  have hh : (∑ y, table q F I A y * charges G hq x a y) =
      ∑ b ∈ branches I (cap I t), Stage.contract A (r b) := by
    change (∑ y, grid ev univ A y * weight w (cap I t) y) = _
    unfold grid Stage.contract
    simp_rw [sum_mul,mul_assoc]
    rw [sum_comm,sum_comm (s:=branches I (cap I t))]
    apply sum_congr rfl
    intro k _
    rw [← mul_sum, commute_weight, ← mul_sum]
    rfl
  rw [hh]
  have hk : (∑ b ∈ branches I (cap I t), Stage.contract A (r b)) =
      ∑ b, Stage.contract A (r b) := by
    apply sum_subset (subset_univ _)
    intro b _ hb
    have ht : cap I t < ones b := lt_of_not_ge fun hw => hb (mem_filter.mpr ⟨mem_univ _,hw⟩)
    apply hA (univ.filter fun i => b i = true) (by rw [bool_count]; exact ht)
    intro i hi
    dsimp [r]
    rw [(mem_filter.mp hi).2]
    exact residual _ _ _ _
  rw [hk]
  unfold Stage.contract
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [← mul_sum,← prod_of_sums (fun i b => act G hq (a i) (x i) b (k i))]
  simp_rw [total]

def coeff (x r : I → F) (j : ℕ) (T : (I → F) → F) : F :=
  ∑ a ∈ orders I q 1 j,
    (∑ y ∈ addr G x, T y * charges G hq x a y) * ∏ i, (r i)^(a i)

theorem coeff_correct (A : (I → ZMod q) → F) (hA : valid G A) (u r : I → F)
    (z : F) {j : ℕ} (hj : j ≤ Fintype.card I) :
    coeff G hq (atNode u r z) r j (table q F I A) =
      (taylor z (along 1 u r univ A)).coeff j := by
  rw [coeff, expansion]
  apply sum_congr rfl
  intro a ha
  have hs : (∑ i, a i) ≤ Fintype.card I := (mem_filter.mp ha).2 ▸ hj
  rw [recover G hq A hA _ a hs,sum_mul]
  apply sum_congr rfl
  intro k _
  rw [mul_assoc,← prod_mul_distrib]
  simp only [deriv,jet,one_mul]

end
end DEPIR.Single
