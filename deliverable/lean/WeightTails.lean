import WeightRank
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Elementary finite fourth-moment bound for the rank of the error.
It suffices for the single-server-privacy work exponent without
using a real-valued exponential tail inequality. -/

open Finset
namespace DEPIR.Binary
noncomputable section

def deviation (u k : ℕ) : ℤ := 2*(bits u k : ℤ) - u

lemma dev_even (u k : ℕ) : deviation (u+1) (2*k) = deviation u k - 1 := by
  unfold deviation
  rw [bits, show 2*k%2=0 by omega, show 2*k/2=k by omega, zero_add]
  push_cast
  ring

lemma dev_odd (u k : ℕ) : deviation (u+1) (2*k+1) = deviation u k + 1 := by
  unfold deviation
  rw [bits, show (2*k+1)%2=1 by omega, show (2*k+1)/2=k by omega]
  push_cast
  ring

lemma pairs (n : ℕ) (f : ℕ → ℤ) :
    (∑ k ∈ range (2*n), f k) = ∑ k ∈ range n, (f (2*k)+f (2*k+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih, add_assoc]

theorem moments (u : ℕ) :
    (∑ k ∈ range (2^u), (deviation u k)^2) = (2:ℤ)^u * u ∧
    (∑ k ∈ range (2^u), (deviation u k)^4) = (2:ℤ)^u * (3*(u:ℤ)^2 - 2*u) := by
  induction u with
  | zero => simp [deviation,bits]
  | succ u ih =>
    constructor
    · rw [pow_succ', pairs]
      simp_rw [dev_even,dev_odd, show ∀ x : ℤ, (x-1)^2+(x+1)^2=2*x^2+2 by intro; ring]
      rw [sum_add_distrib, ← mul_sum, ih.1, sum_const, card_range, nsmul_eq_mul]
      push_cast
      ring
    · rw [pow_succ', pairs]
      simp_rw [dev_even,dev_odd, show ∀ x : ℤ, (x-1)^4+(x+1)^4=2*x^4+12*x^2+2 by intro; ring]
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ih.1, ih.2, sum_const,
        card_range, nsmul_eq_mul]
      push_cast
      ring

theorem tail_count (u h : ℕ) :
    ((low u h).card + (high u h).card) * h^4 ≤ 2^u * (3*u^2) := by
  let t := low u h ∪ high u h
  have hd : Disjoint (low u h) (high u h) := by
    rw [disjoint_left]
    intro k ha hb
    simp only [low,high,mem_filter,mem_univ,true_and] at ha hb
    omega
  have hu : (∑ k ∈ t, (h:ℤ)^4) ≤ ∑ k ∈ t, (deviation u k.val)^4 := by
    apply sum_le_sum
    intro k hk
    rcases mem_union.mp hk with hk|hk
    · have he := (mem_filter.mp hk).2
      calc
        _ ≤ (-deviation u k.val)^4 := by
          apply pow_le_pow_left₀ (by positivity)
          unfold deviation
          omega
        _ = _ := by ring
    · have he := (mem_filter.mp hk).2
      apply pow_le_pow_left₀ (by positivity)
      unfold deviation
      omega
  have hv : (∑ k ∈ t, (deviation u k.val)^4) ≤
      ∑ k : Fin (2^u), (deviation u k.val)^4 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => by positivity)
  rw [Fin.sum_univ_eq_sum_range (fun k => (deviation u k)^4),(moments u).2] at hv
  have hw := hu.trans hv
  rw [sum_const,nsmul_eq_mul,show t.card = _ from card_union_of_disjoint hd] at hw
  have hx : (↑((low u h).card + (high u h).card) : ℤ) * (h:ℤ)^4 ≤
      (2:ℤ)^u * (3*(u:ℤ)^2) :=
    hw.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity))
  exact_mod_cast hx

/-- The moments must agree only at indices of binary weight below h. -/
theorem fourth_rank {F : Type*} [Field F] [CharP F 2] (u h a : ℕ)
    (Y : Finset F) (c : F → F)
    (he : ∀ j < 2^u, bits u j < h → (∑ y ∈ Y, c y * y^j) = if j=a then 1 else 0) :
    (operator u (error a Y c)).rank * h^4 ≤ 2^u * (3*u^2) :=
  (Nat.mul_le_mul_right _ (moment_rank u h a Y c he)).trans (tail_count u h)

end
end DEPIR.Binary

