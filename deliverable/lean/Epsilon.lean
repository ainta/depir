import AllLengths
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A statement in real exponents. It counts the complete bit transcript
for every possible tuple of messages. No running time model is assumed. -/
namespace DEPIR.Multi

theorem upload_power {b k n : ℕ} (hk : 0 < k) (hb : 2^b ≤ n) :
    b^k ≤ k^k * n := by
  have h : b ≤ k * 2^(b/k) := (Nat.lt_mul_div_succ b hk).le.trans
    (Nat.mul_le_mul_left k Nat.lt_two_pow_self)
  apply (Nat.pow_le_pow_left h k).trans
  rw [mul_pow, ← pow_mul, Nat.mul_comm (b/k) k]
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_div_le b k)).trans hb)

theorem real_bound {B C n k : ℕ} {ε : ℝ}
    (hn : 0 < n) (hk : 0 < k) (h : 1 ≤ ε * (k:ℝ)) (hp : B^k ≤ C^k * n) :
    (B : ℝ) ≤ C * (n : ℝ)^ε := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  apply le_of_pow_le_pow_left₀ hk.ne' (by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ n)]
  have hcast : (B:ℝ)^k ≤ (C:ℝ)^k * n := by exact_mod_cast hp
  refine hcast.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn' h

/-- For every positive real ε there is a fixed number of servers and
a fixed probe coefficient that work for all n ≥ 1. The tape and each
message fit in floor(log₂ n) bits. The last inequality includes all
uploaded bits as well as all raw bits sent by the servers. -/
theorem epsilon (ε : ℝ) (hε : 0 < ε) :
    let k := ⌈1 / ε⌉₊
    ∃ s C t : ℕ, 2 ≤ s ∧ s ≤ 2^(1+18496*k^2) ∧ 0 < C ∧ 17*k < t ∧
      ∀ n : ℕ, 0 < n → ∃ (P : BitScheme n) (b : ℕ),
        P.Good s C t ∧ Nonempty (P.Query ≃ (Fin b → Bool)) ∧ b ≤ Nat.log 2 n ∧
        (∀ x, ((P.read x).card : ℝ) ≤ C * (n : ℝ)^ε) ∧
        (∀ messages, ((s*b + P.total messages : ℕ) : ℝ) ≤
          ((s*(k+C) : ℕ) : ℝ) * (n : ℝ)^ε) := by
  intro k
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have h : 1 ≤ ε * (k:ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp (Nat.le_ceil (1/ε))
  obtain ⟨s,w,N,t,hs,hS,hw,_,hN,ht,g⟩ := all_lengths k hk
  let C := max w N
  refine ⟨s,C,t,hs,hS,hw.trans_le (le_max_left _ _),ht,?_⟩
  intro n hn
  let c := if N ≤ n then w else N
  have hc : c ≤ C := by unfold c C; split <;> omega
  obtain ⟨P,hP,hx,hm⟩ := g n hn
  obtain ⟨b,hb,he⟩ := hP.fair
  refine ⟨P,b,?_,he,Nat.le_log_of_pow_le (by decide) hb,?_,?_⟩
  · refine { hP with probes := ?_ }
    intro x
    exact (hP.probes x).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc t))
  · intro x
    exact real_bound hn hk h ((hx x).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc k)))
  · intro messages
    have hu := real_bound hn hk h (upload_power hk hb)
    have hd : (P.total messages : ℝ) ≤ ((s*C : ℕ):ℝ) * (n : ℝ)^ε :=
      real_bound hn hk h ((hm messages).trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left s hc) k)))
    rw [Nat.cast_add, Nat.cast_mul, Nat.mul_add, Nat.cast_add, Nat.cast_mul, add_mul,
      mul_assoc (s:ℝ) (k:ℝ)]
    exact add_le_add (mul_le_mul_of_nonneg_left hu (by positivity)) hd

end DEPIR.Multi
