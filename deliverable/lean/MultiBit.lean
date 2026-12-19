import BitTheorem
import MultiProtocol

/-! Bit-level result with a quadratic dependence of log s on the
reciprocal probe exponent. All constants below are explicit. -/
namespace DEPIR.Multi
noncomputable section

def servers (t : ℕ) := 2*size t*(size t-1)
def threshold (t : ℕ) := size t ^ (2 * (t*size t)^2) * width t

theorem bit_protocol {t L : ℕ} (ht : t = 2^L) (n : ℕ) (hn : threshold t ≤ n) :
    ∃ P : BitScheme n, P.Good (servers t) (width t) t := by
  classical
  have ht0 : 0 < t := by rw [ht]; positivity
  have hw : 0 < width t := by unfold width; positivity
  have hq : 1 < size t := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hw.ne'
  let F := GaloisField 2 (width t)
  let _ : Fintype F := Fintype.ofFinite F
  have hc : Fintype.card F = size t := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 (width t) hw.ne'
  let bits : F ≃ (Fin (width t) → Bool) := Fintype.equivOfCardEq (by
    rw [hc,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,size])
  obtain ⟨m,hl,hu,hb⟩ := Single.choose_m hw hq (2*(t*size t)^2) hn
  obtain ⟨G,D,p,_,hD,hprobes,hdb,_⟩ := protocol F ht hc (Fin m)
  rw [Fintype.card_fin] at hD
  obtain ⟨pos⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin n) (β := Fin (2*size t) × Fin D × Fin (width t)) (by
      simp only [Fintype.card_prod,Fintype.card_fin]
      exact Single.fits ht0 hq hl hb hD)
  choose enc he using hdb
  exact ⟨Single.layout (rule G hc) bits pos p enc,
    Single.packed (rule G hc) hc bits pos p enc hw rfl hu hprobes he⟩

lemma scale_probe {n w t k B : ℕ} (hn : 0 < n) (hk : 0 < k) (ht : 17*k ≤ t)
    (hp : B^t ≤ w^t * n^17) : B^k ≤ w^k * n := by
  have ht0 : 0 < t := by omega
  apply (Nat.pow_le_pow_iff_left ht0.ne').mp
  rw [← pow_mul, Nat.mul_comm k t, pow_mul]
  apply (Nat.pow_le_pow_left hp k).trans
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,Nat.mul_comm t k]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn ht)

/-- For any k ≥ 1, the same scheme has at most w n^(1/k)
raw bit probes at each server, with log₂ s ≤ 1+18496 k².
The constants and threshold are chosen before the database length. -/
theorem arbitrary (k : ℕ) (hk : 0 < k) :
    ∃ s w N t : ℕ, s ≤ 2^(1+18496*k^2) ∧ w ≤ 9248*k^2 ∧ 17*k ≤ t ∧
      ∀ n ≥ N, ∃ P : BitScheme n, P.Good s w t ∧
        ∀ x, (P.read x).card ^ k ≤ w^k * n := by
  let L := (Nat.log 2 (17*k)).succ
  let t := 2^L
  have ht : 17*k ≤ t := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (17*k)).le
  have hT : t ≤ 34*k := by
    have h := Nat.pow_log_le_self 2 (show 17*k ≠ 0 by positivity)
    unfold t L
    rw [pow_succ]
    omega
  have hw : width t ≤ 9248*k^2 := by
    apply (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hT 2)).trans
    exact le_of_eq (by ring)
  refine ⟨servers t,width t,threshold t,t,?_,hw,ht,?_⟩
  · unfold servers
    apply (Nat.mul_le_mul_left (2*size t) (Nat.sub_le _ 1)).trans
    unfold size
    rw [mul_assoc,← pow_add]
    conv_lhs => lhs; rw [← pow_one 2]
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  intro n hn
  obtain ⟨P,hP⟩ := bit_protocol (show t = 2^L from rfl) n hn
  have hn0 : 0 < n := by
    apply lt_of_lt_of_le _ hn
    have ht0 : 0 < t := by omega
    unfold threshold size width
    positivity
  exact ⟨P,hP,fun x => scale_probe hn0 hk ht (hP.probes x)⟩

end
end DEPIR.Multi

