import SingleDecode

/-! Part 6. Counts in natural numbers. A letter in the cheap
set has mass q. Every other letter has mass one. -/
open Finset
namespace DEPIR.Single
noncomputable section

variable {F I : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Fintype I] [DecidableEq I] {q t : ℕ} [NeZero q]
  (G : Form q t F)

def mass (x y : F) : ℕ := if y-x ∈ insert 0 G.Y then q else 1

omit [Fintype F] in
theorem pay (x y : F) : mass G x y * q ^ outside G x y = q := by
  unfold mass outside
  split <;> simp

theorem small_mass (hq : Fintype.card F = q) (ht : 0 < t) (x : F) :
    ∑ y, mass G x y ≤ q * 2 ^ (6*t^2) := by
  let S := insert 0 G.Y
  have hS : S.card ≤ 2^(4*t^2) + 1 := (card_insert_le _ _).trans (Nat.add_le_add_right G.small _)
  have h : 1 + S.card ≤ 2^(6*t^2) := by
    have ht' : 0 < t^2 := by positivity
    have hp : 1 ≤ 2^(4*t^2) := Nat.succ_le_of_lt (by positivity)
    have hm := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4*t^2+2 ≤ 6*t^2 by omega)
    rw [pow_add] at hm
    omega
  rw [← Equiv.sum_comp (Equiv.addLeft x) (mass G x)]
  calc
    _ ≤ ∑ y : F, (1 + if y ∈ S then q else 0) := by
      apply sum_le_sum
      intro y _
      simp only [mass, Equiv.coe_addLeft,add_sub_cancel_left,S]
      split <;> omega
    _ = q * (1 + S.card) := by
      rw [sum_add_distrib, ← sum_filter,filter_mem_eq_inter,univ_inter]
      simp [hq,mul_add,mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ h

theorem volume (hq : Fintype.card F = q) (ht : 0 < t) (x : I → F) :
    (addr G x).card ≤ (2^(6*t^2)) ^ Fintype.card I *
      q^(14*Fintype.card I/t) := by
  let m := Fintype.card I
  let B := 14*m/t
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (NeZero.pos q) m)
  calc
    _ = ∑ _y ∈ addr G x, q^m := by simp [Nat.mul_comm]
    _ ≤ ∑ y ∈ addr G x, (∏ i, mass G (x i) (y i)) * q^B := by
      apply sum_le_sum
      intro y hy
      have hy' : (∑ i, outside G (x i) (y i)) ≤ B :=
        (Nat.le_div_iff_mul_le ht).mpr (by rw [mul_comm]; exact (mem_filter.mp hy).2)
      apply le_trans _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (NeZero.pos q) hy'))
      rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
      simp [pay,m]
    _ ≤ ∑ y : I → F, (∏ i, mass G (x i) (y i)) * q^B :=
       sum_le_sum_of_subset (subset_univ _)
    _ = (∏ i, ∑ y, mass G (x i) y) * q^B := by
      rw [← sum_mul, ← prod_of_sums (fun i => mass G (x i))]
    _ ≤ (∏ _i : I, q * 2^(6*t^2)) * q^B := by
      apply Nat.mul_le_mul_right
      exact prod_le_prod' (fun i _ => small_mass G hq ht (x i))
    _ = _ := by simp [m,B,mul_pow,mul_assoc]

theorem probe_power (G : Form (size t) t F) (hq : Fintype.card F = size t)
    (ht : 0 < t) (x : I → F) :
    (addr G x).card ^ t ≤ size t ^ (17*Fintype.card I) := by
  apply le_trans (Nat.pow_le_pow_left (volume G hq ht x) t)
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul]
  let m := Fintype.card I
  have he : 6*t^2 * (m*t) = width t * (3*m) := by unfold width;ring
  change 2 ^ (6*t^2 * (m*t)) * size t ^ (14*m/t*t) ≤ size t ^ (17*m)
  rw [he,pow_mul 2 (width t)]
  change size t ^ (3*m) * size t ^ (14*m/t*t) ≤ _
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by positivity)
  have := Nat.div_mul_le_self (14*m) t
  omega

end
end DEPIR.Single
