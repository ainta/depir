import MultiDecode

/-! Price the first stage at which an offset is available.
The stage caps decay twice as fast as the prices rise. -/
open Finset
namespace DEPIR.Multi
noncomputable section
open scoped Classical

lemma series (B L : ℕ) :
    (∑ l ∈ range L, 2^l * (B / 4^l)) ≤ 2*B := by
  have h (k : ℕ) :
      2^k * (∑ l ∈ range k, 2^l * (B / 4^l)) + 2*B ≤ 2^k*(2*B) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hb : 2^k * (2^k * (B / 4^k)) ≤ B := by
        rw [← mul_assoc,← sq,← scale]
        exact Nat.mul_div_le B _
      rw [sum_range_succ,pow_succ, mul_comm ((2:ℕ)^k) 2,mul_assoc,mul_assoc,
        mul_add ((2:ℕ)^k)]
      omega
  exact Nat.le_of_mul_le_mul_left ((Nat.le_add_right _ _).trans (h L)) (by positivity)

variable {F I : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]
  {q t L : ℕ} [NeZero q] (G : Form q t L F)

def cost (z y : F) :=
  price t 0 + ∑ l ∈ range L, if ¬ inside G z l y then price t l else 0

omit [DecidableEq F] in
lemma bounded (x y : I → F) (hy : y ∈ addr G x) :
    (∑ i, cost G (x i) (y i)) ≤ 112*t*Fintype.card I := by
  have hh (l : ℕ) (hl : l ∈ range L) :
      (∑ i, if ¬inside G (x i) l (y i) then price t l else 0) ≤
      16*t*(2^l*(3*Fintype.card I / 4^l)) := by
    simp only [addr,Stage.readLimits,mem_filter] at hy
    have h := hy.2 l (mem_range.mp hl) ()
    simp only [allHits,true_and,caps] at h
    rw [← sum_filter,sum_const,smul_eq_mul,mul_comm,price,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)
  unfold cost
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,sum_comm]
  apply le_trans (Nat.add_le_add_left (sum_le_sum hh) _)
  rw [← mul_sum]
  apply le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (series (3*Fintype.card I) L)) _)
  unfold price
  exact le_of_eq (by ring)

omit [Fintype F] [DecidableEq F] in
lemma pay_until (z y : F) (j : ℕ) (hj : j ≤ L)
    (hu : ∀ l < j, ¬inside G z l y) :
    price t j ≤ cost G z y := by
  have he : price t j = price t 0 + ∑ l ∈ range j, price t l := by
    clear hj hu
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ, ← add_assoc,← ih]
      unfold price
      rw [pow_succ,← mul_assoc,mul_two]
  rw [he,cost]
  apply Nat.add_le_add_left
  apply le_trans _ (sum_le_sum_of_subset (range_mono hj))
  apply sum_le_sum
  intro l hl
  rw [if_pos (hu l (mem_range.mp hl))]

end
end DEPIR.Multi

