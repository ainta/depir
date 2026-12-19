import Instance

/-! A strict sub-square-root numerical certificate with integers only
after applying the two-parameter volume bound. No logarithms. -/
open Finset
namespace DEPIR.Example14
noncomputable section

lemma small_base : (Cycle.enumerator 16383 127 129 (1/8) (1/64))^128 ≤ (2:ℝ)^127 := by
  norm_num [Cycle.enumerator]

set_option exponentiation.threshold 4000 in
lemma large_base : (2:ℝ)^3583 ≤ (16383:ℝ)^256 := by
  exact_mod_cast (show (2:ℕ)^3583 ≤ 16383^256 by decide)

lemma charge (R B m : ℕ) (hr : R * 4000 ≤ 2001 * m) (hb : B * 4000 ≤ 1001 * m) :
    (254*m + (9*R + 6*B)*256)*10000 ≤ 3583*(4999*m) := by linarith only [hr, hb, Nat.zero_le m]

set_option maxRecDepth 4096 in
lemma power_bound (R B m : ℕ) (hr : R * 4000 ≤ 2001 * m) (hb : B * 4000 ≤ 1001 * m)
    (p : ℝ) (hp : 0 ≤ p)
    (hc : p * ((1/8)^R * (1/64)^(R+B)) ≤
        (Cycle.enumerator 16383 127 129 (1/8) (1/64)) ^ m) :
    p^10000 ≤ (16383:ℝ)^(4999*m) := by
  let z := Cycle.enumerator 16383 127 129 (1/8) (1/64)
  have hdiv : p ≤ z ^ m * 2 ^ (9*R+6*B) := by
    have hi : ((1/8:ℝ)^R * (1/64)^(R+B)) = 1 / 2^(9*R+6*B) := by
      rw [one_div, one_div, inv_pow, inv_pow, ← mul_inv,
        show 9*R + 6*B = 3*R + 6*(R+B) by omega, pow_add (2:ℝ) (3*R), pow_mul (2:ℝ) 3, pow_mul (2:ℝ) 6]
      norm_num
    rw [hi, ← div_eq_mul_one_div] at hc
    exact (div_le_iff₀ (by positivity : (0:ℝ) < 2 ^ (9*R+6*B))).mp hc
  have hbase : z^256 ≤ (2:ℝ)^254 := by
    rw [show 256 = 128*2 by decide, show 254 = 127*2 by decide, pow_mul, pow_mul]
    exact pow_le_pow_left₀ (by unfold Cycle.enumerator; norm_num) small_base _
  have hpow : p^256 ≤ (2:ℝ)^(254*m + (9*R+6*B)*256) := by
    apply le_trans (pow_le_pow_left₀ hp hdiv 256)
    rw [mul_pow, ← pow_mul z, Nat.mul_comm m 256, pow_mul z, pow_add (2:ℝ) (254*m), pow_mul 2 254,
      pow_mul 2 (9*R+6*B)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (by unfold z Cycle.enumerator; norm_num) hbase _) (by positivity)
  have hh : (p^10000)^256 ≤ ((16383:ℝ)^(4999*m))^256 := by
    rw [← pow_mul, Nat.mul_comm 10000, pow_mul, ← pow_mul (16383:ℝ), Nat.mul_comm (4999*m), pow_mul 16383]
    apply le_trans (pow_le_pow_left₀ (pow_nonneg hp 256) hpow 10000)
    rw [← pow_mul]
    apply le_trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (charge R B m hr hb))
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) large_base _
  by_contra! h
  exact (not_lt_of_ge hh) (pow_lt_pow_left₀ h (by positivity) (by decide))

variable {F I : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype I] [DecidableEq I]

/-- At field size 16384, take total degree 8192 m and at most
floor(1001 m/4000) exceptional positions.  All q-1 nonzero labels are used.
The allowed probes, even including unused positions, have exponent ≤ 0.4999. -/
theorem certified (hq : Fintype.card F = 16383 + 1)
    (T : Finset F) (hT : T.card = 16383) (z : I → F) (x : I → Fˣ) :
    let R := radius I (8192 * Fintype.card I) 2 T
    let B := 1001 * Fintype.card I / 4000
    let P := permitted (fun i => (fullCycle F hq).toll (split F) (z i) (x i)) R B
    P.card ^ 10000 ≤ (16383:ℕ)^(4999*Fintype.card I) := by
  intro R B P
  have hr : R*4000 ≤ 2001*Fintype.card I := by
    unfold R radius
    rw [hT]
    omega
  have hb : B*4000 ≤ 1001*Fintype.card I := Nat.div_mul_le_self _ _
  have hc : (P.card : ℝ) * ((1/8)^R * (1/64)^(R+B)) ≤
        (Cycle.enumerator 16383 127 129 (1/8) (1/64)) ^ Fintype.card I :=
    (fullCycle F hq).two_factor_bound (split F) (by change 127 ≠ 0; decide) (by change 129 ≠ 0; decide)
      R B z x (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact_mod_cast power_bound R B (Fintype.card I) hr hb P.card (by positivity) hc

end
end DEPIR.Example14
