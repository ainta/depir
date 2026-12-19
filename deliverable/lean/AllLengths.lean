import Consequences

/-!
Positive parameters and a closed all-length corollary. For small n one
server's reply to a constant query is the entire database. The other
servers replicate this answer so the same BitScheme interface applies.
The large-n bound retains the coefficient w from MultiBit.lean.
-/
open Finset
namespace DEPIR
noncomputable section

namespace BitScheme

def full (n s : ℕ) (hs : 0 < s) : BitScheme n where
  Server := Fin s
  Cell := Fin n
  Query := Unit
  store db _ := db
  ask _ _ _ := ()
  read _ := univ
  decode i _ answers := answers ⟨0,hs⟩ ⟨i,mem_univ i⟩

theorem full_good {n s w t k : ℕ} (hs : 0 < s) (hn : 0 < n) (h : n ≤ w) :
    (full n s hs).Good s w t ∧
    ∀ x, ((full n s hs).read x).card ^ k ≤ w^k * n := by
  have aux (j : ℕ) : n^j ≤ w^j * n :=
    (Nat.pow_le_pow_left h j).trans (Nat.le_mul_of_pos_right _ hn)
  constructor
  · constructor
    · exact Fintype.card_fin s
    · exact (Fintype.card_fin n).le
    · exact ⟨0, by change Fintype.card Unit = 2^0; decide,by rw [pow_zero]; omega⟩
    · intro x
      simpa [full] using (Nat.pow_le_pow_left h t).trans
        (Nat.le_mul_of_pos_right _ (pow_pos hn 17))
    · intro db i r
      rfl
    · intro i j a
      exact ⟨Equiv.refl _,fun _ => rfl⟩
  · intro x
    simpa [full] using aux k

end BitScheme

namespace Multi

theorem parameters {k : ℕ} (hk : 0 < k) :
    ∃ t L : ℕ, t = 2^L ∧ 17*k < t ∧ t ≤ 34*k ∧
      2 ≤ servers t ∧ servers t ≤ 2^(1+18496*k^2) ∧
      0 < width t ∧ width t ≤ 9248*k^2 ∧ 0 < threshold t := by
  let L := (Nat.log 2 (17*k)).succ
  let t := 2^L
  have ht : 17*k < t := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (17*k)
  have hT : t ≤ 34*k := by
    have h := Nat.pow_log_le_self 2 (show 17*k ≠ 0 by positivity)
    unfold t L
    rw [pow_succ]
    omega
  have ht0 : 0 < t := by omega
  have hw : width t ≤ 9248*k^2 := by
    apply (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hT 2)).trans
    exact le_of_eq (by ring)
  have hw0 : 0 < width t := by unfold width; positivity
  have hq : 1 < size t := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hw0.ne'
  refine ⟨t,L,rfl,ht,hT,?_,?_,hw0,hw,?_⟩
  · unfold servers
    exact (Nat.le_mul_of_pos_right 2 (by omega : 0 < size t)).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  · unfold servers
    apply (Nat.mul_le_mul_left (2*size t) (Nat.sub_le _ 1)).trans
    unfold size
    rw [mul_assoc,← pow_add]
    conv_lhs => lhs; rw [← pow_one 2]
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · unfold threshold
    exact Nat.mul_pos (pow_pos (by omega) _) hw0

/-- For every positive k the server count and both bit coefficients are
fixed before n is quantified. Above N the per-server bound uses w, and
below N it uses N. The last inequality even allows arbitrary messages. -/
theorem all_lengths (k : ℕ) (hk : 0 < k) :
    ∃ s w N t : ℕ, 2 ≤ s ∧ s ≤ 2^(1+18496*k^2) ∧
      0 < w ∧ w ≤ 9248*k^2 ∧ 0 < N ∧ 17*k < t ∧
      ∀ n : ℕ, 0 < n →
        let C := if N ≤ n then w else N
        ∃ P : BitScheme n, P.Good s C t ∧
          (∀ x, (P.read x).card ^ k ≤ C^k * n) ∧
          (∀ messages, P.total messages ^ k ≤ (s*C)^k * n) := by
  obtain ⟨t,L,ht,hkt,_,hs,hs',hw,hw',hN⟩ := parameters hk
  refine ⟨servers t,width t,threshold t,t,hs,hs',hw,hw',hN,hkt,?_⟩
  intro n hn
  dsimp only
  split
  · next h =>
      obtain ⟨P,hP⟩ := bit_protocol ht n h
      have hp (x : P.Query) := scale_probe hn hk hkt.le (hP.probes x)
      exact ⟨P,hP,hp,hP.total_bound hp⟩
  · next h =>
      have hs0 : 0 < servers t := by omega
      obtain ⟨hP,hp⟩ := BitScheme.full_good (t:=t) (k:=k) hs0 hn
        (le_of_not_ge h)
      exact ⟨BitScheme.full n (servers t) hs0,hP,hp,hP.total_bound hp⟩

end Multi
end
end DEPIR
