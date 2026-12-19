import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
The finite algebra of the decoder.  The result is independent of the
field construction.  A type of variables I, a set of exponent letters K,
and a set of grid letters Y are arbitrary.  A branch bit equal to true
selects the correction.  No assumption is made on the coefficients c.
-/

open Finset
namespace DEPIR

variable {I K Y F : Type*} [Fintype I] [DecidableEq I] [Fintype Y]
  [CommSemiring F]

/-- Count ones in a Boolean vector. -/
def ones (b : I → Bool) : ℕ := ∑ i, (b i).toNat

/-- The correction branches kept by the decoder. -/
def branches (I : Type*) [Fintype I] [DecidableEq I] (B : ℕ) : Finset (I → Bool) :=
  univ.filter fun b => ones b ≤ B

/-- The single-coordinate identity is a sum of two transforms. -/
def part (ev : Y → K → F) (w : I → Bool → Y → F)
    (i : I) (b : Bool) (k : K) : F := ∑ y, ev y k * w i b y

/-- The data table, with zero coefficients outside the allowed set. -/
def grid (ev : Y → K → F) (S : Finset (I → K)) (c : (I → K) → F)
    (y : I → Y) : F := ∑ k ∈ S, c k * ∏ i, ev (y i) (k i)

/-- Probed value times the truncated decoder coefficient at one address. -/
def weight (w : I → Bool → Y → F) (B : ℕ) (y : I → Y) : F :=
  ∑ b ∈ branches I B, ∏ i, w i (b i) (y i)

lemma prod_of_sums (w : I → Y → F) :
    (∏ i, ∑ a, w i a) = ∑ a : I → Y, ∏ i, w i (a i) := by
  simpa only [Fintype.piFinset_univ] using
    (prod_univ_sum (fun _ : I => (univ : Finset Y)) w)

/-- Only after summing over all one-coordinate probes does a correction
vanish. No pointwise vanishing of its Fourier coefficients is assumed. -/
theorem truncate {ev : Y → K → F} {w : I → Bool → Y → F}
    {bad : K → Bool} {k : I → K} {B : ℕ}
    (hk : ones (bad ∘ k) ≤ B)
    (hz : ∀ i a, bad a = false → part ev w i true a = 0) :
    (∑ b ∈ branches I B, ∏ i, part ev w i (b i) (k i)) =
      ∏ i, ∑ b, part ev w i b (k i) := by
  rw [prod_of_sums]
  apply sum_subset (filter_subset _ _)
  intro b _ hb
  by_contra h
  apply hb
  apply mem_filter.mpr
  refine ⟨mem_univ _, le_trans ?_ hk⟩
  unfold ones
  apply sum_le_sum
  intro i hi
  cases hbi : b i <;> cases hki : bad (k i) <;>
    simp [Function.comp, hki]
  exact h (prod_eq_zero hi (by rw [hbi]; exact hz _ _ hki))

lemma commute_weight {ev : Y → K → F} {w : I → Bool → Y → F}
    {B : ℕ} {k : I → K} :
    (∑ y : I → Y, (∏ i, ev (y i) (k i)) * weight w B y) =
    ∑ b ∈ branches I B, ∏ i, part ev w i (b i) (k i) := by
  unfold weight part
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [prod_of_sums]
  exact sum_congr rfl fun _ _ => prod_mul_distrib.symm

/-- The actual decoder: only addresses from P occur on the left.  The
right is the desired linear combination of exact multivariate coefficients.
The result holds for each multi-index of Taylor orders separately. -/
theorem decode {ev : Y → K → F} {w : I → Bool → Y → F}
    {bad : K → Bool} {B : ℕ} {S : Finset (I → K)}
    {P : Finset (I → Y)} {M : I → K → F}
    (c : (I → K) → F)
    (hk : ∀ k ∈ S, ones (bad ∘ k) ≤ B)
    (hz : ∀ i a, bad a = false → part ev w i true a = 0)
    (hl : ∀ i a, (∑ b, part ev w i b a) = M i a)
    (hp : ∀ y b, ones b ≤ B → (∏ i, w i (b i) (y i)) ≠ 0 → y ∈ P) :
    (∑ y ∈ P, grid ev S c y * weight w B y) = ∑ k ∈ S, c k * ∏ i, M i (k i) := by
  classical
  have he : (∑ y ∈ P, grid ev S c y * weight w B y) =
      (∑ y, grid ev S c y * weight w B y) := by
    apply sum_subset (subset_univ _)
    intro y _ hy
    have hw : weight w B y = 0 := by
      apply sum_eq_zero
      intro b hb
      by_contra hh
      exact hy (hp y b (mem_filter.mp hb).2 hh)
    rw [hw, mul_zero]
  rw [he]
  unfold grid
  simp_rw [sum_mul, mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hkm
  rw [← mul_sum, commute_weight, truncate (hk k hkm) hz]
  simp_rw [hl]

/-- Read limits for the two-factor proof.  A zero coordinate has charge 2,
even if the address symbol happens to equal the identity. -/
def permitted (cost : I → Y → ℕ) (R B : ℕ) : Finset (I → Y) :=
  univ.filter fun y =>
    (∑ i, if 0 < cost i (y i) then 1 else 0 : ℕ) ≤ R ∧
    (∑ i, cost i (y i)) ≤ R+B

theorem two_budgets {w : I → Bool → Y → F}
    {cost : I → Y → ℕ} {R B : ℕ} {j : I → ℕ} {zero : I → Bool}
    (horder : (∑ i, j i) + 2 * ones zero ≤ R)
    (hloc : ∀ i b y, w i b y ≠ 0 →
      (if 0 < cost i y then 1 else 0 : ℕ) ≤ j i + (zero i).toNat ∧
      cost i y ≤ j i + 2 * (zero i).toNat + b.toNat)
    (y : I → Y) (b : I → Bool) (hb : ones b ≤ B)
    (hw : (∏ i, w i (b i) (y i)) ≠ 0) :
    y ∈ permitted cost R B := by
  have ha (i : I) := hloc i (b i) (y i)
    (fun he => hw (prod_eq_zero (mem_univ i) he))
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_, ?_⟩
  · apply le_trans (sum_le_sum (s := univ) fun i _ => (ha i).1)
    rw [sum_add_distrib]
    unfold ones at horder
    omega
  · apply le_trans (sum_le_sum (s := univ) fun i _ => (ha i).2)
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
    exact Nat.add_le_add horder hb

end DEPIR

