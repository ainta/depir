import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The counts and zero-based bucket selection in Section 4.1. W is a
suffix alphabet (e.g. strings of a fixed length), K a single letter, S a
pair of statistics. A finite set covering the attainable scores suffices.
No order on the original exponents is required. -/

open Finset
namespace DEPIR.Unranking

variable {K W S : Type*} [Fintype K] [Fintype W] [DecidableEq S]

def count (score : W → S) (s : S) := ∑ w, if score w = s then 1 else 0

theorem histogram (score : W → S) (V : Finset S) (hc : ∀ w, score w ∈ V) (f : S → ℕ) :
    ∑ s ∈ V, count score s * f s = ∑ w, f (score w) := by
  simp only [count,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  simp [ite_mul,hc w]

/-- The dynamic program for prefixing one letter. -/
theorem update (score : W → S) (V : Finset S) (hc : ∀ w, score w ∈ V)
    (step : K → S → S) (t : S) :
    count (fun p : K × W => step p.1 (score p.2)) t =
      ∑ k, ∑ s ∈ V, count score s * (if step k s = t then 1 else 0) := by
  unfold count
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun k _ => (histogram score V hc (fun s => if step k s = t then 1 else 0)).symm

def length (keep : K → S → Bool) (s : S) :=
  ∑ k, if keep k s then 1 else 0

def bucket (score : W → S) (V : Finset S) (keep : K → S → Bool) (r : ℕ) :=
  ∑ s ∈ V, count score s * (if r < length keep s then 1 else 0)

theorem child (score : W → S) (V : Finset S) (hc : ∀ w, score w ∈ V)
    (keep : K → S → Bool) (r : ℕ) :
    bucket score V keep r = ∑ w, if r < length keep (score w) then 1 else 0 :=
  histogram score V hc (fun s => if r < length keep s then 1 else 0)

theorem sum_child (score : W → S) (V : Finset S) (hc : ∀ w, score w ∈ V)
    (keep : K → S → Bool) :
    ∑ r ∈ range (Fintype.card K), bucket score V keep r =
      ∑ p : K × W, if keep p.1 (score p.2) then 1 else 0 := by
  simp_rw [child score V hc keep]
  rw [sum_comm,Fintype.sum_prod_type,sum_comm (s:=univ (α:=K))]
  apply sum_congr rfl
  intro w _
  have hle : length keep (score w) ≤ Fintype.card K := by
    unfold length
    calc
      _ ≤ ∑ _ : K, 1 := sum_le_sum fun k _ => by split <;> omega
      _ = _ := by simp
  have he : (range (Fintype.card K)).filter (· < length keep (score w)) =
      range (length keep (score w)) := by
    ext r
    simp only [mem_filter,mem_range]
    omega
  rw [← sum_filter,he,sum_const,card_range]
  simp [length]

/-- Scan buckets left to right, skipping every empty bucket. -/
def locate : ℕ → (ℕ → ℕ) → ℕ → ℕ × ℕ
  | 0, _, _ => (0,0)
  | n+1, f, i =>
    if i < f 0 then (0,i)
    else
      let a := locate n (fun r => f (r+1)) (i - f 0)
      (a.1+1,a.2)

theorem locate_spec (n : ℕ) (f : ℕ → ℕ) (i : ℕ) (hi : i < ∑ r ∈ range n, f r) :
    let a := locate n f i
    a.1 < n ∧ a.2 < f a.1 ∧ i = (∑ r ∈ range a.1, f r) + a.2 := by
  induction n generalizing f i with
  | zero => simp at hi
  | succ n ih =>
    rw [locate]
    split
    · next h => simp [h]
    · next h =>
      rw [sum_range_succ'] at hi
      have H := ih (fun r => f (r+1)) (i-f 0) (by omega)
      dsimp only at H ⊢
      refine ⟨by omega,H.2.1,?_⟩
      rw [sum_range_succ']
      omega

/-- One recursive decision returns a legal next row and a legal ordinal
for that child's predicate. This includes zero-length preceding buckets. -/
theorem next_row (score : W → S) (V : Finset S) (hc : ∀ w, score w ∈ V)
    (keep : K → S → Bool) (i : ℕ)
    (hi : i < ∑ p : K × W, if keep p.1 (score p.2) then 1 else 0) :
    let f := bucket score V keep
    let a := locate (Fintype.card K) f i
    a.1 < Fintype.card K ∧
      a.2 < (∑ w, if a.1 < length keep (score w) then 1 else 0) ∧
      i = (∑ r ∈ range a.1, f r) + a.2 := by
  rw [← sum_child score V hc keep] at hi
  obtain ⟨hr,hv,he⟩ := locate_spec _ _ i hi
  rw [child score V hc keep] at hv
  exact ⟨hr,hv,he⟩

end DEPIR.Unranking
