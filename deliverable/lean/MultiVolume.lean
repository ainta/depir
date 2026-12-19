import MultiMass

/-! Total probe count. Per letter we pay at most 112t bits in
average price and another 2t bits for the sum of the masses. -/
open Finset
namespace DEPIR.Multi
noncomputable section

variable {F I : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Fintype I] [DecidableEq I] {t L : ℕ} (G : Form (size t) t L F)

theorem volume (ht : t = 2^L) (hq : Fintype.card F = size t) (x : I → F) :
    (addr G x).card ≤ 2^(114*t*Fintype.card I) := by
  let m := Fintype.card I
  let W := 2^price t L
  let B := 112*t*m
  apply Nat.le_of_mul_le_mul_left _ (show 0 < W^m by unfold W; positivity)
  calc
    _ = ∑ _y ∈ addr G x, W^m := by simp [Nat.mul_comm]
    _ ≤ ∑ y ∈ addr G x, (∏ i, mass G (x i) (y i)) * 2^B := by
      apply sum_le_sum
      intro y hy
      apply le_trans _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
        (by decide : 0 < 2) (bounded G x y hy)))
      rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
      apply le_trans _ (prod_le_prod' (fun i _ => pay G (x i) (y i)))
      simp [m,W]
    _ ≤ ∑ y : I → F, (∏ i, mass G (x i) (y i)) * 2^B :=
      sum_le_sum_of_subset (subset_univ _)
    _ = (∏ i, ∑ y, mass G (x i) y) * 2^B := by
      rw [← sum_mul, ← prod_of_sums (fun i => mass G (x i))]
    _ ≤ (∏ _i : I, W * 2^(2*t)) * 2^B := by
      apply Nat.mul_le_mul_right
      exact prod_le_prod' (fun i _ => small_mass G ht hq (x i))
    _ = _ := by
      rw [prod_const,card_univ,mul_pow,← pow_mul 2 (2*t),mul_assoc,← pow_add 2 (2*t*Fintype.card I)]
      have he : 2*t*Fintype.card I + B = 114*t*Fintype.card I := by unfold B m; ring
      rw [he]

theorem probe_power (ht : t = 2^L) (hq : Fintype.card F = size t) (x : I → F) :
    (addr G x).card ^ t ≤ size t ^ (17*Fintype.card I) := by
  apply le_trans (Nat.pow_le_pow_left (volume G ht hq x) t)
  unfold size width
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  ring_nf
  gcongr
  omega

end
end DEPIR.Multi

