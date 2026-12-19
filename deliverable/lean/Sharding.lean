import Consequences

/-! The one-extra-server wrapper of Section 4.2. The first theorem sums the
bit bounds over actual stored blocks, including the unencoded remainder.
The mask for each request has its own length. Each request corresponds to
one participating chunk and one position in the input digit group. -/
namespace DEPIR.Sharding
open Finset

theorem storage {I : Type*} (blocks : Finset I) (payload table : I → ℕ)
    {s n omitted raw : ℕ} (hs : 0 < s) (hn : s ≤ n) (ho : omitted ≤ n)
    (balanced : n < s * (omitted + 1))
    (accounting : (∑ i ∈ blocks, payload i) + raw = n - omitted)
    (ratio : ∀ i ∈ blocks, (2*s) * table i ≤ (2*s+1) * payload i) :
    (∑ i ∈ blocks, table i) + raw ≤ n := by
  have hpos : 1 ≤ omitted := by
    by_contra! h
    have : omitted = 0 := by omega
    rw [this,Nat.zero_add,Nat.mul_one] at balanced
    omega
  have hsize : n ≤ (2*s+1)*omitted := by
    calc
      n ≤ s*(omitted+1) := balanced.le
      _ ≤ s*(omitted+omitted) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hpos _)
      _ ≤ (2*s+1)*omitted := by nlinarith
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*s by positivity)
  calc
    _ ≤ (2*s+1)*((∑ i ∈ blocks, payload i) + raw) := by
      rw [mul_add,mul_add,mul_sum,mul_sum]
      exact Nat.add_le_add (sum_le_sum ratio) (Nat.mul_le_mul_right _ (by omega))
    _ = (2*s+1)*(n-omitted) := by rw [accounting]
    _ ≤ 2*s*n := by
      apply Nat.le_of_add_le_add_right (b := (2*s+1)*omitted)
      rw [← mul_add,Nat.sub_add_cancel ho]
      nlinarith

variable {J F : Type*} [Field F] {m : J → ℕ}

/-- The complete tuple of messages seen at one physical server. -/
def masked (label : J → F) (u r : (j : J) → Fin (m j) → F) :=
  fun j => atNode (u j) (r j) (label j)

def takePrefix {M n : ℕ} (le : n ≤ M) (x : Fin M → F) : Fin n → F :=
  fun i => x (Fin.castLE le i)

theorem prefix_query {M n : ℕ} (le : n ≤ M) (u r : Fin M → F) (t : F) :
    takePrefix le (atNode u r t) = atNode (takePrefix le u) (takePrefix le r) t := rfl

theorem joint (label : J → F) (nz : ∀ j, label j ≠ 0)
    (u v : (j : J) → Fin (m j) → F) :
    ∃ π : Equiv.Perm ((j : J) → Fin (m j) → F),
      ∀ r, masked label u r = masked label v (π r) := by
  choose p hp using fun j => privacy (u j) (v j) (label j) (nz j)
  refine ⟨Equiv.piCongrRight p,?_⟩
  intro r
  funext j
  exact hp j (r j)

/-- Arbitrary deterministic postprocessing includes using any number of
public prefixes, all probes and the responses on a fixed database. -/
theorem views [Fintype J] [Fintype F] [DecidableEq J] (label : J → F) (nz : ∀ j, label j ≠ 0)
    (u v : (j : J) → Fin (m j) → F) {A : Type*}
    (view : ((j : J) → Fin (m j) → F) → A) (a : A) :
    Nat.card {r // view (masked label u r) = a} =
    Nat.card {r // view (masked label v r) = a} := by
  obtain ⟨π,h⟩ := joint label nz u v
  exact Nat.card_congr (Equiv.subtypeEquiv π fun r => by rw [h r])

end DEPIR.Sharding
