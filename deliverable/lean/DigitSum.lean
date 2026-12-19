import Carries

/-! Recover the exact base-Q digit sum after the shift by 2^h. The
top extra digit can be kept explicitly (its Frobenius index is t). -/

open Finset
namespace DEPIR.Binary
noncomputable section

def digit (b x i : ℕ) := x / (2^b)^i % (2^b)
def mass (b d x : ℕ) := ∑ i ∈ range d, digit b x i

lemma digit_next (b x i : ℕ) : digit b x (i+1) = digit b (x/2^b) i := by
  simp only [digit,pow_succ',Nat.div_div_eq_div_mul]

lemma mass_next (b d x : ℕ) : mass b (d+1) x = mass b d (x/2^b) + x%2^b := by
  unfold mass
  rw [sum_range_succ']
  simp only [digit_next]
  simp [digit]

lemma mass_zero (b d : ℕ) : mass b d 0 = 0 := by simp [mass,digit]

lemma digit_value (b d x : ℕ) (h : x < (2^b)^d) :
    (∑ i ∈ range d, digit b x i * (2^b)^i) = x := by
  induction d generalizing x with
  | zero =>
    rw [pow_zero] at h
    simp [show x=0 by omega]
  | succ d ih =>
    rw [pow_succ'] at h
    rw [sum_range_succ']
    simp_rw [digit_next,pow_succ,← mul_assoc,← sum_mul]
    rw [ih _ (Nat.div_lt_of_lt_mul h)]
    have := Nat.mod_add_div x (2^b)
    rw [show digit b x 0=x%2^b by simp [digit],pow_zero,mul_one,mul_comm]
    omega

theorem digit_stats (b d x : ℕ) (h : x < (2^b)^d) :
    fee b (mass b d x) ≤ bits (b*d) x ∧ mass b d x ≡ x [MOD 2^b-1] := by
  induction d generalizing x with
  | zero =>
    rw [pow_zero] at h
    rw [show x=0 by omega,mass_zero,fee_empty,bits_zero]
    exact ⟨le_rfl,Nat.ModEq.refl _⟩
  | succ d ih =>
    rw [pow_succ'] at h
    obtain ⟨hfee,hm⟩ := ih _ (Nat.div_lt_of_lt_mul h)
    rw [mass_next]
    have hq : 0 < 2^b := by positivity
    constructor
    · rw [Nat.mul_succ,add_comm (b*d),split_bits]
      apply le_trans (fee_add _ _ _)
      rw [fee_small b _ (Nat.mod_lt _ hq),bits_mod]
      omega
    · have he : 2^b ≡ 1 [MOD 2^b-1] := Nat.modEq_sub hq
      have hx : mass b d (x/2^b) ≡ 2^b*(x/2^b) [MOD 2^b-1] := by
        simpa only [one_mul] using he.symm.mul hm
      simpa only [Nat.div_add_mod] using hx.add (Nat.ModEq.refl (x%2^b))

theorem mass_shift (b t h a j : ℕ) (hb : h ≤ b) (ha : 0 < a)
    (hs : 2^h*a < 2^b-1) (hj : j < (2^b)^t)
    (hw : bits (b*t) j ≤ h) (hm : j ≡ a [MOD 2^b-1]) :
    mass b (t+1) (2^h*j) = 2^h*a := by
  have hq : 2^h*j < (2^b)^(t+1) := by
    rw [pow_succ']
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) hb))
      (Nat.mul_lt_mul_of_pos_left hj (by positivity))
  obtain ⟨hf,hv⟩ := digit_stats _ _ _ hq
  have he : bits (b*(t+1)) (2^h*j) = bits (b*t) j := by
    rw [show b*(t+1)=h+b*t+(b-h) by rw [Nat.mul_succ]; omega,split_bits,shift_bits]
    have hx : 2^h*j < 2^(h+b*t) := by
      rw [pow_add,pow_mul]
      exact Nat.mul_lt_mul_of_pos_left hj (by positivity)
    rw [Nat.div_eq_of_lt hx,bits_zero,add_zero]
  rw [he] at hf
  exact cyclic_id b h a _ hb ha hs (hf.trans hw) (hv.trans (hm.mul_left _))

/-- For t Frobenius conjugates, the zeroth and t-th components are
both at the distinguished node. A surviving monomial cannot live only
on these two components unless the original moment is the desired one. -/
theorem monomial_separation (b t h a j : ℕ) (ht : 0 < t) (hb : h ≤ b)
    (ha : 0 < a) (hs : 2^h*a < 2^b-1) (hj : j < (2^b)^t)
    (hw : bits (b*t) j ≤ h) (hm : j ≡ a [MOD 2^b-1]) :
    (∀ i, 0 < i → i < t → digit b (2^h*j) i = 0) ↔ j=a := by
  have hq : 2^h*j < (2^b)^(t+1) := by
    rw [pow_succ']
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) hb))
      (Nat.mul_lt_mul_of_pos_left hj (by positivity))
  have h0 : 0 < 2^b := by positivity
  constructor
  · intro H
    have hv := digit_value _ _ _ hq
    have he := mass_shift b t h a j hb ha hs hj hw hm
    unfold mass at he
    rw [sum_range_succ, sum_eq_single 0 (fun i hi hn => H i (by omega) (mem_range.mp hi))
      (by simp [ht])] at he
    rw [sum_range_succ, sum_eq_single 0 (fun i hi hn => by
        rw [H i (by omega) (mem_range.mp hi),zero_mul]) (by simp [ht]),pow_zero,mul_one] at hv
    have hlt : digit b (2^h*j) t < 2^h := by
      apply lt_of_le_of_lt (Nat.mod_le _ _)
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      exact Nat.mul_lt_mul_of_pos_left hj (by positivity)
    have hd : 2^h ∣ digit b (2^h*j) 0 := by
      simp only [digit,pow_zero,Nat.div_one]
      exact (Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 hb)).mpr (dvd_mul_right _ _)
    have ht0 : 2^h ∣ digit b (2^h*j) t :=
      (Nat.dvd_add_right hd).mp (he.symm ▸ dvd_mul_right _ _)
    have hz := Nat.eq_zero_of_dvd_of_lt ht0 hlt
    rw [hz,add_zero] at he
    rw [hz,zero_mul,add_zero,he] at hv
    exact Nat.mul_left_cancel (by positivity) hv.symm
  · rintro rfl i hi _
    unfold digit
    have he : 2^h*j < (2^b)^i :=
      lt_of_lt_of_le (by omega) (Nat.le_pow hi)
    rw [Nat.div_eq_of_lt he,Nat.zero_mod]

end
end DEPIR.Binary

