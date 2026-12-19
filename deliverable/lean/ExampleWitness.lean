import Consequences

/-! Close the field hypothesis and test non-vacuity of the separate
16383-label field block. The bit-level wrappers use other constructions. -/
namespace DEPIR.Example14
open Finset
noncomputable section

abbrev ConcreteField := GaloisField 2 14
local instance : Fintype ConcreteField := Fintype.ofFinite _
local instance : DecidableEq ConcreteField := Classical.decEq _

theorem cardinality : Fintype.card ConcreteField = 16383+1 := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 14 (by decide)

theorem has_payload (I : Type) [Fintype I] : (expOK ConcreteField I).Nonempty := by
  classical
  let k : ZMod 16383 := 8192
  have hk : k.val = 8192 := by decide +revert
  have hmod := congrArg ZMod.val (value_cast k)
  rw [hk] at hmod
  have hmod' : (((value k : ZMod 16383)).val : ℤ) = 8192 := by exact_mod_cast hmod
  rw [ZMod.val_intCast] at hmod'
  clear hmod
  have h1 := first_lt k
  have h2 := second_lt k
  have hb : (split ConcreteField).bad k = false := by
    by_contra h
    have h' := bad_outside (F:=ConcreteField) k (Bool.eq_true_of_not_eq_false h)
    unfold value at hmod' h'
    omega
  refine ⟨fun _ => k,mem_filter.mpr ⟨mem_univ _,?_,?_⟩⟩
  · simp only [sum_const,card_univ,smul_eq_mul]
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ hk.le
  · simp [ones, hb]

set_option exponentiation.threshold 10000 in
/-- The full finite-field block with a nonempty payload for every m.
A single encoder is chosen before quantifying the target and the tape. -/
theorem concrete (m : ℕ) :
    let F := ConcreteField
    let I := Fin m
    let D := (expOK F I).card
    0 < D ∧ (16383^m-D)*m ≤ 2*16383^2*16383^m ∧
    (labels F).card = 16383 ∧
    (∀ z : I → F, (probes cardinality z).card ^ 10000 ≤ (16383:ℕ)^(4999*m)) ∧
    ∃ (point : Fin D → I → Fˣ) (enc : (Fin D → F) → (I → Fˣ) → F),
      Function.Injective point ∧
      (∀ db i r, client cardinality (tapePoint (point i)) r
        (fun t => reply cardinality (enc db) (atNode (tapePoint (point i)) r t.val)) = db i) ∧
      (∀ i j, ∀ t ∈ labels F, ∃ π : Equiv.Perm (I → F), ∀ r,
        atNode (tapePoint (point i)) r t = atNode (tapePoint (point j)) (π r) t) := by
  dsimp only
  refine ⟨card_pos.mpr (has_payload _),?_,size_labels cardinality,?_,?_⟩
  · simpa only [Fintype.card_fin] using rate ConcreteField (Fin m)
  · intro z
    simpa only [Fintype.card_fin] using size_probes cardinality z
  obtain ⟨p,hp,he⟩ := correct cardinality (Fin m)
  choose enc h using he
  exact ⟨p,enc,hp,h,fun i j => private_queries (p i) (p j)⟩

end
end DEPIR.Example14
