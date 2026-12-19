import BitLayout
import Mathlib.FieldTheory.Finite.GaloisField

/-! Main bit-probe theorem. No field-size assumptions remain.
For each positive integer t, take w = 2 t³, q = 2^w. For all
sufficiently large n there is a perfectly private, always correct
scheme with 2q(q-1) servers, at most n bits stored per server and
a per-server bit-probe count B satisfying B^t ≤ w^t n^17.
The scheme has one round of raw reads. Time complexity is proved on paper.
See also MultiBit for the stronger multiscale result. -/
namespace DEPIR.Single
noncomputable section

def servers (t : ℕ) := 2*size t*(size t-1)
def threshold (t : ℕ) := size t ^ (2 * (t*size t)^2) * width t

theorem bit_protocol (t : ℕ) (ht : 0 < t) (n : ℕ) (hn : threshold t ≤ n) :
    ∃ P : BitScheme n, P.Good (servers t) (width t) t := by
  classical
  have hw : 0 < width t := by unfold width; positivity
  have hq : 1 < size t := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hw.ne'
  let F := GaloisField 2 (width t)
  let _ : Fintype F := Fintype.ofFinite F
  have hc : Fintype.card F = size t := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 (width t) hw.ne'
  let bits : F ≃ (Fin (width t) → Bool) := Fintype.equivOfCardEq (by
    rw [hc,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin])
  obtain ⟨m,hl,hu,hb⟩ := choose_m hw hq (2*(t*size t)^2) hn
  obtain ⟨G,D,p,_,hD,hprobes,hdb,_⟩ := protocol F t ht hc (Fin m)
  rw [Fintype.card_fin] at hD
  obtain ⟨pos⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin n) (β := Fin (2*size t) × Fin D × Fin (width t)) (by
      simp only [Fintype.card_prod,Fintype.card_fin]
      exact fits ht hq hl hb hD)
  choose enc he using hdb
  exact ⟨layout (rule G hc) bits pos p enc,packed (rule G hc) hc bits pos p enc hw rfl hu hprobes he⟩

/-- For any requested reciprocal exponent 1/k, the number of
servers and the bit coefficient are fixed before n is chosen. -/
theorem arbitrary (k : ℕ) (hk : 0 < k) :
    ∃ s w N : ℕ, ∀ n ≥ N, ∃ P : BitScheme n, P.Good s w (17*k) := by
  refine ⟨servers (17*k),width (17*k),threshold (17*k),?_⟩
  intro n hn
  exact bit_protocol _ (by positivity) n hn

end
end DEPIR.Single
