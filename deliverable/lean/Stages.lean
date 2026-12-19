import Truncation

/-!
Exact expansion in arbitrarily many stages. A branch number d means
that a coordinate left the residual path at stage d. At level l we may
see only the capped index min(d,l+1). The entire remaining tail of
a coordinate's coefficients is the row of that level's residual.
Crucially, we only assume cancellation after summing a whole fiber.
-/

open Finset
namespace DEPIR.Stage
noncomputable section
open scoped Classical

variable {I Y F : Type*} [Fintype I] [DecidableEq I] [Fintype Y] [CommSemiring F]

def paths (I : Type*) [Fintype I] [DecidableEq I] (L : ℕ) : Finset (I → ℕ) :=
  Fintype.piFinset (fun _ => range (L+1))

def cut (l : ℕ) (d : I → ℕ) : I → ℕ := fun i => min (d i) (l+1)

def allowed (ok : ℕ → (I → ℕ) → Prop) (k : ℕ) (d : I → ℕ) :=
  ∀ l < k, ok l (cut l d)

def kept (L k : ℕ) (ok : ℕ → (I → ℕ) → Prop) : Finset (I → ℕ) :=
  (paths I L).filter (allowed ok k)

def contract (A : (I → Y) → F) (v : I → Y → F) : F :=
  ∑ y, A y * ∏ i, v i (y i)

def row (w : I → ℕ → Y → F) (d : I → ℕ) : I → Y → F :=
  fun i => w i (d i)

def block (L l r : ℕ) : Finset ℕ :=
  (range (L+1)).filter (fun d => min d (l+1) = r)

def prefixRows (w : I → ℕ → Y → F) (L l : ℕ) (p : I → ℕ) : I → Y → F :=
  fun i a => ∑ d ∈ block L l (p i), w i d a

def charge (w : I → ℕ → Y → F) (ok : ℕ → (I → ℕ) → Prop) (L : ℕ) (y : I → Y) : F :=
  ∑ d ∈ kept L L ok, ∏ i, w i (d i) (y i)

omit [Fintype I] [DecidableEq I] in
lemma cut_cut {j k : ℕ} (h : j ≤ k) (d : I → ℕ) : cut j (cut k d) = cut j d := by
  funext i
  simp only [cut]
  omega

omit [Fintype I] [DecidableEq I] in
lemma allowed_cut (ok : ℕ → (I → ℕ) → Prop) {j k : ℕ} (h : j ≤ k+1) (d : I → ℕ) :
    allowed ok j (cut k d) ↔ allowed ok j d := by
  unfold allowed
  exact forall_congr' fun l => forall_congr' fun (hl : l < j) => by
    rw [cut_cut (by omega : l ≤ k)]

lemma cut_mem (L k : ℕ) (d : I → ℕ) (hd : d ∈ paths I L) : cut k d ∈ paths I L := by
  simp only [paths, Fintype.mem_piFinset, mem_range, cut] at hd ⊢
  intro i
  specialize hd i
  omega

lemma fiber (L k : ℕ) (p : I → ℕ) :
    ((paths I L).filter fun d => cut k d = p) =
      Fintype.piFinset (fun i => block L k (p i)) := by
  ext d
  simp only [paths, block, Fintype.mem_piFinset, mem_filter, funext_iff, cut,
    forall_and]

lemma group_sum (A : (I → Y) → F) (w : I → ℕ → Y → F) (L k : ℕ) (p : I → ℕ) :
    (∑ d ∈ paths I L with cut k d = p, contract A (row w d)) =
      contract A (prefixRows w L k p) := by
  rw [fiber]
  unfold contract
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← mul_sum]
  unfold prefixRows row
  rw [prod_univ_sum]

lemma filtered_fiber (L j k : ℕ) (ok : ℕ → (I → ℕ) → Prop) (p : I → ℕ)
    (h : j ≤ k+1) :
    ((kept L j ok).filter (fun d => cut k d = p)) =
      if allowed ok j p then (paths I L).filter (fun d => cut k d = p) else ∅ := by
  ext d
  by_cases hd : cut k d = p
  · subst p
    by_cases ha : allowed ok j d <;> simp [kept, allowed_cut ok h, ha]
  · split <;> simp [hd]

theorem one_step (A : (I → Y) → F) (w : I → ℕ → Y → F)
    (ok : ℕ → (I → ℕ) → Prop) (L k : ℕ)
    (hz : ∀ p ∈ paths I L, ¬ ok k p → contract A (prefixRows w L k p) = 0) :
    (∑ d ∈ kept L (k+1) ok, contract A (row w d)) =
    ∑ d ∈ kept L k ok, contract A (row w d) := by
  have hm (j : ℕ) : ∀ d ∈ kept L j ok, cut k d ∈ paths I L :=
    fun d hd => cut_mem L k d (mem_filter.mp hd).1
  rw [← sum_fiberwise_of_maps_to (hm (k+1)), ← sum_fiberwise_of_maps_to (hm k)]
  apply sum_congr rfl
  intro p hp
  rw [filtered_fiber L (k+1) k ok p le_rfl, filtered_fiber L k k ok p (by omega)]
  by_cases hc : cut k p = p
  · by_cases ha : allowed ok (k+1) p
    · have hb : allowed ok k p := fun l hl => ha l (by omega)
      simp [ha, hb]
    rw [if_neg ha, sum_empty]
    split
    · next hb =>
      rw [group_sum]
      symm
      apply hz p hp
      intro hok
      apply ha
      intro l hl
      by_cases he : l = k
      · subst l
        rwa [hc]
      exact hb l (by omega)
    · simp
  · have he : ((paths I L).filter fun d => cut k d = p) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro d hd
      apply hc
      rw [← (mem_filter.mp hd).2, cut_cut le_rfl]
    simp [he]

theorem truncate (A : (I → Y) → F) (w : I → ℕ → Y → F)
    (ok : ℕ → (I → ℕ) → Prop) (L : ℕ)
    (hz : ∀ l < L, ∀ p ∈ paths I L, ¬ ok l p → contract A (prefixRows w L l p) = 0) :
    (∑ d ∈ kept L L ok, contract A (row w d)) =
      contract A (fun i a => ∑ d ∈ range (L+1), w i d a) := by
  have h : ∀ k ≤ L, (∑ d ∈ kept L k ok, contract A (row w d)) =
      contract A (fun i a => ∑ d ∈ range (L+1), w i d a) := by
    intro k
    induction k with
    | zero =>
      intro _
      have he : kept L 0 ok = paths I L := by ext; simp [kept,allowed]
      rw [he]
      unfold contract
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      rw [← mul_sum, prod_univ_sum]
      rfl
    | succ k ih =>
      intro hk
      rw [one_step A w ok L k (hz k hk)]
      exact ih (by omega)
  exact h L le_rfl

/-- The storage-dependent input to the decoder is confined to P. -/
theorem decode (A : (I → Y) → F) (w : I → ℕ → Y → F)
    (ok : ℕ → (I → ℕ) → Prop) (L : ℕ) (P : Finset (I → Y))
    (hz : ∀ l < L, ∀ p ∈ paths I L, ¬ ok l p → contract A (prefixRows w L l p) = 0)
    (hp : ∀ y d, d ∈ kept L L ok → (∏ i, w i (d i) (y i)) ≠ 0 → y ∈ P) :
    (∑ y ∈ P, A y * charge w ok L y) =
      contract A (fun i a => ∑ d ∈ range (L+1), w i d a) := by
  have ht : (∑ y ∈ P, A y * charge w ok L y) =
      ∑ y, A y * charge w ok L y := by
    apply sum_subset (subset_univ P)
    intro y _ hy
    have hzero : charge w ok L y = 0 := by
      apply sum_eq_zero
      intro d hd
      by_contra hw
      exact hy (hp y d hd hw)
    rw [hzero, mul_zero]
  rw [ht, ← truncate A w ok L hz]
  unfold charge contract row
  simp_rw [mul_sum]
  rw [sum_comm]

end
end DEPIR.Stage

