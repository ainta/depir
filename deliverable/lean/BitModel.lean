import SingleProtocol
import Mathlib.Data.Nat.Log

/-! A bit-probe model. The decoder can only see the raw stored bits
read in response to its queries. Perfect privacy is permutation
coupling at each server. All types in the model are finite. -/
namespace DEPIR
open Finset

structure BitScheme (n : ℕ) where
  Server : Type
  Cell : Type
  Query : Type
  [servers : Fintype Server]
  [cells : Fintype Cell]
  [queries : Fintype Query]
  store : (Fin n → Bool) → Server → Cell → Bool
  ask : Fin n → Query → Server → Query
  read : Query → Finset Cell
  decode : (i : Fin n) → (r : Query) → ((s : Server) → read (ask i r s) → Bool) → Bool

attribute [instance] BitScheme.servers BitScheme.cells BitScheme.queries

/-- The same type is used for the tape and one server's query.
The variable w is the number of bits in one field symbol. -/
structure BitScheme.Good {n : ℕ} (P : BitScheme n) (s w t : ℕ) : Prop where
  count : Fintype.card P.Server = s
  storage : Fintype.card P.Cell ≤ n
  tape : ∃ b : ℕ, Fintype.card P.Query = 2^b ∧ 2^b ≤ n
  probes : ∀ x, (P.read x).card ^ t ≤ w^t * n^17
  correct : ∀ db i r, P.decode i r (fun j y => P.store db j y.val) = db i
  private_queries : ∀ i j k, ∃ π : Equiv.Perm P.Query, ∀ r, P.ask i r k = P.ask j (π r) k

namespace Single

/-- A deliberately simple packing. Use 2q disjoint groups. Every group
stores one equal-sized block. Only the desired group's answers are
used by the client. This is independent of the sharper sharding lemma
for a single additional server in the written proof. -/
theorem choose_m {n w q : ℕ} (hw : 0 < w) (hq : 1 < q) (N : ℕ)
    (hn : q ^ N * w ≤ n) :
    ∃ m : ℕ, N ≤ m ∧ q^m*w ≤ n ∧ n < q^m*q*w := by
  have hl := (Nat.le_div_iff_mul_le hw).mpr hn
  have hp : 0 < n/w := (pow_pos (by omega : 0 < q) N).trans_le hl
  refine ⟨Nat.log q (n/w),Nat.le_log_of_pow_le hq hl,?_,?_⟩
  · exact (Nat.le_div_iff_mul_le hw).mp (Nat.pow_log_le_self q hp.ne')
  · rw [← Nat.pow_succ]
    exact (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_pow_succ_log_self hq _)

theorem fits {t n m D q w : ℕ} (ht : 0 < t) (hq : 1 < q)
    (hl : 2 * (t*q)^2 ≤ m) (hn : n < q^m*q*w)
    (hD : (q^m-D)*m ≤ q^m*(t*q)^2) :
    n ≤ 2*q*(D*w) := by
  have hp : 0 < (t*q)^2 := by positivity
  have hh : (q^m-D)*2 ≤ q^m := by
    apply Nat.le_of_mul_le_mul_right _ hp
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ hl).trans hD
  have h2 : q^m ≤ 2*D := by omega
  calc
    _ ≤ q^m*q*w := hn.le
    _ ≤ 2*D*q*w := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)
    _ = _ := by ring

end Single
end DEPIR
