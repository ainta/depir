import WeightTails

/-! Binary carry bounds for the low-weight moments. No finite-field
assumptions are needed here. The auxiliary cost counts the low b bits
and charges the unreduced quotient at face value. -/

namespace DEPIR.Binary
noncomputable section

def fee (b n : ℕ) := bits b n + n / 2^b

lemma fee_zero (n : ℕ) : fee 0 n = n := by simp [fee,bits]

lemma fee_next (b n : ℕ) : fee (b+1) n = n%2 + fee b (n/2) := by
  simp only [fee,bits,pow_succ',Nat.div_div_eq_div_mul,add_assoc]

lemma bits_zero (b : ℕ) : bits b 0 = 0 := by
  induction b with
  | zero => rfl
  | succ b ih => simp [bits,ih]

lemma fee_empty (b : ℕ) : fee b 0 = 0 := by simp [fee,bits_zero]

lemma fee_one (b : ℕ) : fee b 1 = 1 := by
  cases b with
  | zero => exact fee_zero _
  | succ b => rw [fee_next]; simp [fee_empty]

lemma fee_add (b x y : ℕ) : fee b (x+y) ≤ fee b x + fee b y := by
  induction b generalizing x y with
  | zero => simp [fee_zero]
  | succ b ih =>
    simp only [fee_next]
    by_cases h : x % 2 + y % 2 < 2
    · rw [show (x+y)/2=x/2+y/2 by omega]
      have := ih (x/2) (y/2)
      omega
    rw [show (x+y)/2=x/2+y/2+1 by omega]
    have hr := ih (x/2+y/2) 1
    rw [fee_one] at hr
    have := ih (x/2) (y/2)
    omega

lemma fee_le (b x : ℕ) : fee b x ≤ x := by
  induction x with
  | zero => rw [fee_empty]
  | succ x ih =>
    have h := fee_add b x 1
    rw [fee_one] at h
    omega

lemma split_bits (b d x : ℕ) :
    bits (b+d) x = bits b x + bits d (x / 2^b) := by
  induction b generalizing x with
  | zero => simp [bits]
  | succ b ih =>
    rw [Nat.succ_add]
    simp only [bits,ih,pow_succ',Nat.div_div_eq_div_mul]
    omega

lemma split_fee (b d x : ℕ) :
    fee (b+d) x = bits b x + fee d (x / 2^b) := by
  simp only [fee,split_bits,pow_add,Nat.div_div_eq_div_mul,add_assoc]

lemma bits_mod (b x : ℕ) : bits b (x%2^b) = bits b x := by
  induction b generalizing x with
  | zero => rfl
  | succ b ih =>
    simp only [bits,pow_succ']
    rw [Nat.mod_mod_of_dvd x (dvd_mul_right _ _),
        Nat.mod_mul_right_div_self, ih]

lemma bits_ones (b : ℕ) : bits b (2^b-1) = b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    have h : 0 < 2^b := by positivity
    rw [bits,pow_succ',show (2*2^b-1)%2=1 by omega, show (2*2^b-1)/2=2^b-1 by omega,ih]
    omega

lemma shift_bits (u h j : ℕ) : bits (h+u) (2^h*j) = bits u j := by
  rw [split_bits,← bits_mod h,Nat.mul_mod_right, bits_zero, Nat.mul_div_cancel_left _ (by positivity)]
  omega

lemma fee_small (b x : ℕ) (h : x < 2^b) : fee b x = bits b x := by
  rw [fee,Nat.div_eq_of_lt h,add_zero]

lemma cyclic_id (b h a n : ℕ) (hb : h ≤ b) (ha : 0 < a) (hs : 2^h*a < 2^b-1)
    (hfee : fee b n ≤ h) (hm : n ≡ 2^h*a [MOD 2^b-1]) : n = 2^h*a := by
  have hq : 0 < 2^b := by positivity
  have hw : n%(2^b-1) = 2^h*a := by
    exact (show n%(2^b-1) = (2^h*a)%(2^b-1) from hm).trans (Nat.mod_eq_of_lt hs)
  let k := n/(2^b-1)
  have hn : 2^h*a+(2^b-1)*k = n := by
    have he := Nat.mod_add_div n (2^b-1)
    rwa [hw] at he
  by_cases hk : k=0
  · rw [hk,mul_zero,add_zero] at hn
    exact hn.symm
  have hr : n+(k-1) = 2^h*a-1 + 2^b*k := by
    rw [Nat.sub_mul,one_mul] at hn
    have hx : 0 < 2^h*a := by positivity
    have hv := Nat.mul_le_mul_right k hq
    omega
  have hu : h ≤ bits b (2^h*a-1) := by
    have ht : (2^h*a-1)%2^h = 2^h-1 := by
      have hx : 0 < 2^h := by positivity
      have he : 2^h*a-1 = (2^h-1)+2^h*(a-1) := by
        rw [Nat.mul_sub,mul_one]
        have := Nat.mul_le_mul_left (2^h) ha
        omega
      rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
    have hh := split_bits h (b-h) (2^h*a-1)
    rw [Nat.add_sub_of_le hb, ← bits_mod h, ht,bits_ones] at hh
    omega
  have he : fee b (n+(k-1)) = bits b (2^h*a-1) + k := by
    rw [hr,fee,Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (by omega : 2^h*a-1<2^b),
       zero_add,← bits_mod b,Nat.add_mul_mod_self_left,bits_mod]
  have hA := fee_add b n (k-1)
  have hB := fee_le b (k-1)
  have hk1 : k ≥ 1 := Nat.pos_of_ne_zero hk
  rw [he] at hA
  have hx := Nat.add_le_add hfee hB
  exact (by omega)

end
end DEPIR.Binary

