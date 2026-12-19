import Stages

/-! Concrete version of staged truncation with error-count caps for
an arbitrary family of orders. Each local branch is the difference
of consecutive approximations. -/

open Finset
namespace DEPIR.Stage
noncomputable section
open scoped Classical

variable {I Y J F : Type*} [Fintype I] [DecidableEq I] [Fintype Y]
  [CommRing F]

/-- S i 0 is zero. S i (l+1) is the approximation at level l, and
S i (L+1) is the exact row. -/
def diff (S : I → ℕ → Y → F) (i : I) (d : ℕ) (a : Y) :=
  S i (d+1) a - S i d a

def limits (hit : J → I → Prop) (B : J → ℕ → ℕ) (l : ℕ) (p : I → ℕ) : Prop :=
  ∀ a, (univ.filter (fun i => hit a i ∧ p i = l+1)).card ≤ B a l

def readLimits (hit : J → I → Prop) (B : J → ℕ → ℕ)
    (inside : I → ℕ → Y → Prop) (L : ℕ) : Finset (I → Y) :=
  univ.filter fun y => ∀ l < L, ∀ a,
    (univ.filter (fun i => hit a i ∧ ¬ inside i l (y i))).card ≤ B a l

omit [DecidableEq I] [Fintype I] [Fintype Y] in
lemma tail_eq (S : I → ℕ → Y → F) (i : I) (l L : ℕ)
    (hl : l < L) (y : Y) :
    (∑ d ∈ block L l (l+1), diff S i d y) = S i (L+1) y - S i (l+1) y := by
  have h : range (L+1) = range (l+1) ∪ block L l (l+1) := by
    ext d
    simp only [mem_range, mem_union, block, mem_filter]
    omega
  have hd : Disjoint (range (l+1)) (block L l (l+1)) := by
    rw [disjoint_left]
    intro d h₁ h₂
    simp only [mem_range, block, mem_filter] at h₁ h₂
    omega
  have ht := sum_range_sub (fun d => S i d y) (L+1)
  rw [h,sum_union hd,sum_range_sub (fun d => S i d y)] at ht
  unfold diff
  rw [eq_sub_iff_add_eq'.mpr ht, sub_sub_sub_cancel_right]

/-- A violation at level l is killed by contracting the table with
too many rows of the level-l error. All other rows are unrestricted. -/
def annihilates (A : (I → Y) → F) (S : I → ℕ → Y → F)
    (hit : J → I → Prop) (B : J → ℕ → ℕ) (L : ℕ) : Prop :=
  ∀ (a : J) (l : ℕ), l < L → ∀ (s : Finset I), B a l < s.card →
    (∀ i ∈ s, hit a i) → ∀ (v : I → Y → F),
    (∀ i ∈ s, ∀ y, v i y = S i (L+1) y - S i (l+1) y) → contract A v = 0

theorem capped (A : (I → Y) → F) (S : I → ℕ → Y → F)
    (hit : J → I → Prop) (B : J → ℕ → ℕ) (L : ℕ) (inside : I → ℕ → Y → Prop)
    (h0 : ∀ i y, S i 0 y = 0)
    (hz : annihilates A S hit B L)
    (hs : ∀ (a : J) i, hit a i → ∀ l < L, ∀ d ≤ l, ∀ y,
      diff S i d y ≠ 0 → inside i l y) :
    (∑ y ∈ readLimits hit B inside L, A y * charge (diff S) (limits hit B) L y)
    = contract A (fun i => S i (L+1)) := by
  have htel : (fun (i : I) (y : Y) => ∑ d ∈ range (L+1), diff S i d y)
      = fun i => S i (L+1) := by
    funext i y
    unfold diff
    rw [sum_range_sub (fun d => S i d y), h0, sub_zero]
  rw [← htel]
  apply decode
  · intro l hl p _ he
    unfold limits at he
    obtain ⟨a,ha⟩ := not_forall.mp he
    apply hz a l hl _ (lt_of_not_ge ha)
    · exact fun i hi => (mem_filter.mp hi).2.1
    intro i hi y
    unfold prefixRows
    rw [(mem_filter.mp hi).2.2,tail_eq _ _ _ _ hl]
  · intro y d hd hw
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro l hl a
    apply le_trans _ ((mem_filter.mp hd).2 l hl a)
    apply card_le_card
    intro i hi
    obtain ⟨hu,hj,hy⟩ := mem_filter.mp hi
    have hn : diff S i (d i) (y i) ≠ 0 := fun he => hw (prod_eq_zero hu he)
    have hle : ¬ d i ≤ l := fun he => hy (hs a i hj l hl (d i) he (y i) hn)
    refine mem_filter.mpr ⟨hu,hj,?_⟩
    unfold cut
    omega

end
end DEPIR.Stage

