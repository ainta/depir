import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Nat.Choose.Lucas

/-! A sum of Hasse derivatives with only high binary weights left
has small rank. The bound is stated using the two finite tail counts
and applies to all coefficients, including the moment errors arising
from a sparse sum of translations. -/

open Finset Matrix
namespace DEPIR.Binary
noncomputable section

variable {F : Type*} [Field F] [CharP F 2]

def bits : ℕ → ℕ → ℕ
| 0, _ => 0
| u+1, k => k % 2 + bits u (k/2)

theorem weight_drop (u k j : ℕ) (h : (k.choose j : F) ≠ 0) :
    bits u (k-j) + bits u j = bits u k := by
  induction u generalizing k j with
  | zero => simp [bits]
  | succ u ih =>
    have he : (k.choose j : F) =
        ((k % 2).choose (j % 2) : F) * ((k / 2).choose (j / 2) : F) := by
      rw [← Nat.cast_mul, CharP.cast_eq_mod F 2 (k.choose j),
          CharP.cast_eq_mod F 2 ((k%2).choose (j%2) * (k/2).choose (j/2))]
      exact congrArg (Nat.cast (R := F))
        (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=2) (n:=k) (k:=j))
    have hc : j ≤ k := le_of_not_gt fun hlt => h (by simp [Nat.choose_eq_zero_of_lt hlt])
    have hd : j%2 ≤ k%2 := le_of_not_gt fun hlt =>
      h (by rw [he,Nat.choose_eq_zero_of_lt hlt,Nat.cast_zero,zero_mul])
    have hr : ((k / 2).choose (j / 2) : F) ≠ 0 :=
      fun hn => h (by rw [he,hn,mul_zero])
    have hv := ih (k/2) (j/2) hr
    simp only [bits]
    rw [show (k-j)/2 = k/2-j/2 by omega]
    omega

omit [CharP F 2] in
lemma rectangle_rank {I : Type*} [Fintype I] (M : Matrix I I F) (s t : Finset I)
    (hz : ∀ i ∉ s, ∀ j ∉ t, M i j = 0) :
    M.rank ≤ s.card + t.card := by
  classical
  let A : Matrix I I F := Matrix.of fun i j => if i ∈ s then M i j else 0
  have ha : A.rank ≤ s.card := by
    apply rank_le_card_of_support_subset
    intro i hi
    by_contra h
    change i ∉ s at h
    exact hi (by funext j; change (if i ∈ s then M i j else 0) = 0; simp [h])
  have hb : (M - A).rank ≤ t.card := by
    rw [← rank_transpose]
    apply rank_le_card_of_support_subset
    intro j hj
    by_contra h
    apply hj
    funext i
    change (M - A) i j = 0
    by_cases hi : i ∈ s
    · simp [A,hi]
    simp [A,hi,hz i hi j h]
  calc
    M.rank = (A+(M-A)).rank := by rw [add_sub_cancel]
    _ ≤ A.rank + (M-A).rank := by
      unfold Matrix.rank
      rw [mulVecLin_add]
      exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
        (Submodule.finrank_add_le_finrank_add_finrank _ _)
    _ ≤ _ := Nat.add_le_add ha hb

def operator (u : ℕ) (a : ℕ → F) : Matrix (Fin (2^u)) (Fin (2^u)) F :=
  Matrix.of fun i k =>
    ∑ j ∈ range (2^u), if i.val+j = k.val then a j * (k.val.choose j : F) else 0

def low (u h : ℕ) := (univ : Finset (Fin (2^u))).filter
  fun i => 2 * bits u i.val + h ≤ u

def high (u h : ℕ) := (univ : Finset (Fin (2^u))).filter
  fun i => u+h < 2 * bits u i.val

theorem error_rank (u h : ℕ) (a : ℕ → F)
    (hn : ∀ j < 2^u, bits u j < h → a j = 0) :
    (operator u a).rank ≤ (low u h).card + (high u h).card := by
  apply rectangle_rank
  intro i hi k hk
  simp only [low, high, mem_filter, mem_univ, true_and] at hi hk
  rw [operator,of_apply]
  apply sum_eq_zero
  intro j hj
  split
  · next hEq =>
    by_cases hc : (k.val.choose j : F) = 0
    · simp [hc]
    have hw := weight_drop u k.val j hc
    rw [show k.val-j = i.val by omega] at hw
    rw [hn j (mem_range.mp hj) (by omega), zero_mul]
  · rfl

/-- Coefficients of D_a minus a sum of translations in the Hasse basis. -/
def error (a : ℕ) (Y : Finset F) (c : F → F) (j : ℕ) :=
  (if j=a then 1 else 0) - ∑ y ∈ Y, c y * y^j

theorem moment_rank (u h a : ℕ) (Y : Finset F) (c : F → F)
    (he : ∀ j < 2^u, bits u j < h → (∑ y ∈ Y, c y * y^j) = if j=a then 1 else 0) :
    (operator u (error a Y c)).rank ≤ (low u h).card + (high u h).card := by
  apply error_rank
  intro j hj hh
  rw [error, he j hj hh, sub_self]

end
end DEPIR.Binary

