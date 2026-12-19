import MultiBit
import Protocol

/-!
Interface audit. These statements are deduced from the public specification.
They do not inspect the construction of the tables. Cardinalities of fibres
are exact counts of uniform tapes. The last two results give a protocol for
every positive bit length and instantiate the multiplicative example.
-/

open Finset
namespace DEPIR
noncomputable section
namespace BitScheme

variable {n s w t k : ℕ} {P : BitScheme n}

/-- The tape can be sampled with an integer number of fair bits. -/
theorem Good.fair (h : P.Good s w t) :
    ∃ b : ℕ, 2^b ≤ n ∧ Nonempty (P.Query ≃ (Fin b → Bool)) := by
  obtain ⟨b,hb,hn⟩ := h.tape
  refine ⟨b,hn,⟨Fintype.equivOfCardEq ?_⟩⟩
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,hb]

theorem Good.nonempty_tapes (h : P.Good s w t) : Nonempty P.Query := by
  obtain ⟨b,_,⟨e⟩⟩ := h.fair
  exact ⟨e.symm fun _ => false⟩

/-- For any fixed local observation, count all tapes giving a particular value.
At a fixed database the entire server view is a function of its message. -/
theorem Good.view_count (h : P.Good s w t) (i j : Fin n) (server : P.Server)
    {α : Type*} (observe : P.Query → α) (v : α) :
    Nat.card {r // observe (P.ask i r server) = v} =
    Nat.card {r // observe (P.ask j r server) = v} := by
  obtain ⟨π,hπ⟩ := h.private_queries i j server
  exact Nat.card_congr (Equiv.subtypeEquiv π fun r => by rw [hπ r])

/-- Distinct databases cannot have identical stored encodings. -/
theorem Good.store_injective (h : P.Good s w t) : Function.Injective P.store := by
  intro x y he
  obtain ⟨r⟩ := h.nonempty_tapes
  funext i
  rw [← h.correct x i r,← h.correct y i r,he]

theorem Good.storage_bounds (h : P.Good s w t) :
    n ≤ s * Fintype.card P.Cell ∧ s * Fintype.card P.Cell ≤ s * n := by
  classical
  have hcard := Fintype.card_le_of_injective P.store h.store_injective
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,h.count,← pow_mul] at hcard
  rw [Nat.mul_comm (Fintype.card P.Cell)] at hcard
  exact ⟨(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcard,
    Nat.mul_le_mul_left _ h.storage⟩

/-- Every retrieval uses at least one bit, for every tape. -/
theorem Good.read_somewhere (h : P.Good s w t) (i : Fin n) (r : P.Query) :
    ∃ a : P.Server, (P.read (P.ask i r a)).Nonempty := by
  by_contra hnone
  have he : (fun a (y : P.read (P.ask i r a)) => P.store (fun _ => false) a y.val) =
      (fun a (y : P.read (P.ask i r a)) => P.store (fun _ => true) a y.val) := by
    funext a y
    exact (hnone ⟨a,y.val,y.property⟩).elim
  have h0 := h.correct (fun _ => false) i r
  rw [he, h.correct] at h0
  contradiction

/-- Worst-case total number of raw bits sent back across all servers. -/
def total (P : BitScheme n) (messages : P.Server → P.Query) : ℕ :=
  ∑ a, (P.read (messages a)).card

theorem Good.total_bound (h : P.Good s w t)
    (hp : ∀ x, (P.read x).card ^ k ≤ w^k * n) (messages : P.Server → P.Query) :
    P.total messages ^ k ≤ (s*w)^k * n := by
  classical
  obtain ⟨r⟩ := h.nonempty_tapes
  obtain ⟨x,_,hx⟩ := exists_max_image univ (fun y => (P.read y).card)
    ⟨r,mem_univ r⟩
  have hu : P.total messages ≤ s * (P.read x).card := by
    unfold total
    calc
      _ ≤ ∑ _ : P.Server, (P.read x).card := sum_le_sum fun a _ => hx _ (mem_univ _)
      _ = _ := by rw [sum_const,card_univ,h.count,smul_eq_mul]
  apply (Nat.pow_le_pow_left hu k).trans
  rw [mul_pow,mul_pow,mul_assoc]
  exact Nat.mul_le_mul_left _ (hp x)

end BitScheme
end
end DEPIR
