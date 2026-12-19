import Volume
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum

/-! A concrete example, with a=127 and b=129. -/
open Finset
namespace DEPIR
noncomputable section

section CRT
variable {a b : ℕ} [NeZero a] [NeZero b]

omit [NeZero b] in
lemma digit_eq {N : ℕ} [NeZero N] (ha : a ∣ N) (cop : Nat.Coprime b a)
    (c : ℤ) (k : ZMod N) :
    (c : ZMod a) + b * (digit a b ha c k : ZMod a) = (k.val : ZMod a) := by
  have hu : IsUnit (b : ZMod a) :=
    (ZMod.coe_unitOfCoprime b cop) ▸ (ZMod.unitOfCoprime b cop).isUnit
  unfold digit
  rw [ZMod.natCast_zmod_val, mul_left_comm, ZMod.mul_inv_of_unit _ hu, mul_one, add_sub_cancel]
  conv_lhs => rw [← ZMod.natCast_zmod_val k, map_natCast]

lemma lift_congruent (ha : a ∣ a*b) (hb : b ∣ a*b) (cop : Nat.Coprime a b)
    (c : ℤ) (k : ZMod (a*b)) :
    ((liftInt a b ha hb c k : ℤ) : ZMod (a*b)) = k := by
  apply (ZMod.chineseRemainder cop).injective
  conv_rhs => rw [← ZMod.natCast_zmod_val k, map_natCast]
  rw [map_intCast]
  apply Prod.ext
  · simpa [liftInt, ZMod.natCast_self] using digit_eq ha cop.symm c k
  · simpa [liftInt, ZMod.natCast_self] using digit_eq hb cop c k

end CRT

namespace Example14
def split (F : Type*) [Field F] : Split 16383 F :=
  crtSplit F 127 129 (by decide) (by decide) (-8064)

def first := digit (N:=16383) 127 129 (by decide) (-8064)
def second := digit (N:=16383) 129 127 (by decide) (-8064)
def value (k : ZMod 16383) : ℤ := -8064 + 129 * (first k : ℤ) + 127 * (second k : ℤ)

lemma value_cast (k : ZMod 16383) : (value k : ZMod 16383) = k := by
  have h := lift_congruent (a:=127) (b:=129) (by decide) (by decide) (by decide) (-8064) k
  simpa only [value, first, second, liftInt, Nat.cast_ofNat] using h

lemma first_lt (k : ZMod 16383) : first k < 127 := by unfold first digit; exact ZMod.val_lt _
lemma second_lt (k : ZMod 16383) : second k < 129 := by unfold second digit; exact ZMod.val_lt _

lemma bad_outside {F : Type*} [Field F] (k : ZMod 16383) (h : (split F).bad k = true) :
    value k < 0 ∨ 16383 ≤ value k := by
  by_contra! h'
  have he : (k.val : ℤ) = value k := by
    calc
      (k.val : ℤ) = (((value k : ZMod 16383)).val : ℤ) :=
        congrArg (fun u : ZMod 16383 => (u.val : ℤ)) (value_cast k).symm
      _ = value k := by
        rw [ZMod.val_intCast]
        exact Int.emod_eq_of_lt h'.1 h'.2
  have hn := of_decide_eq_true h
  apply hn
  simpa only [value, first, second, liftInt, Nat.cast_ofNat] using he.symm

/-- The small triangle i+j < 63 and the half-diagonal i+j=63, i<32. -/
def triangle : Finset (ℕ × ℕ) :=
  (range 63).biUnion (fun i => (range (63-i)).image (fun j => (i,j))) ∪
  (range 32).image (fun i => (i,63-i))

lemma triangle_in {i j : ℕ} (h : -8064 + 129 * (i:ℤ) + 127 * (j:ℤ) < 0) :
    (i,j) ∈ triangle := by
  have hh : i+j < 63 ∨ (i+j = 63 ∧ i < 32) := by omega
  rw [triangle, mem_union]
  rcases hh with h1 | h2
  · left
    rw [mem_biUnion]
    refine ⟨i,mem_range.mpr (by omega),?_⟩
    rw [mem_image]
    exact ⟨j,mem_range.mpr (by omega),rfl⟩
  · right
    rw [mem_image]
    exact ⟨i,mem_range.mpr h2.2, by congr 1; omega⟩

lemma size_triangle : triangle.card ≤ 2048 := by
  apply le_trans (card_union_le _ _)
  apply le_trans (Nat.add_le_add (card_biUnion_le) card_image_le)
  have hh : (∑ i ∈ range 63, ((range (63-i)).image (fun j => (i,j))).card) ≤
      ∑ i ∈ range 63, (63-i) := by
    apply sum_le_sum
    intro i _
    exact card_image_le.trans (card_range _).le
  apply le_trans (Nat.add_le_add hh (card_range 32).le)
  decide

attribute [local irreducible] triangle

lemma error_count (F : Type*) [Field F] :
    (univ.filter fun k : ZMod 16383 => (split F).bad k = true).card ≤ 4096 := by
  let low := univ.filter fun k => value k < 0
  let high := univ.filter fun k => 16383 ≤ value k
  have inj (k l : ZMod 16383) (he : first k = first l) (he' : second k = second l) :
      k = l := by
    have h : value k = value l := by rw [value, value, he, he']
    exact (value_cast k).symm.trans ((congrArg (Int.cast (R:=ZMod 16383)) h).trans (value_cast l))
  have hlo : low.card ≤ triangle.card := by
    apply card_le_card_of_injOn (fun k => (first k, second k))
    · intro k hk
      change (first k, second k) ∈ triangle
      have h : value k < 0 := (mem_filter.mp hk).2
      exact triangle_in (i:=first k) (j:=second k) h
    · intro k _ l _ he
      exact inj k l (congrArg Prod.fst he) (congrArg Prod.snd he)
  have hhi : high.card ≤ triangle.card := by
    apply card_le_card_of_injOn (fun k => (126 - first k, 128 - second k))
    · intro k hk
      change (126-first k, 128-second k) ∈ triangle
      have h : 16383 ≤ value k := (mem_filter.mp hk).2
      have hi := first_lt k
      have hj := second_lt k
      unfold value at h
      exact triangle_in (i:=126-first k) (j:=128-second k) (by omega)
    · intro k _ l _ he
      have hi := first_lt k
      have hj := second_lt k
      have hi' := first_lt l
      have hj' := second_lt l
      simp only [Prod.mk.injEq] at he
      exact inj k l (by omega) (by omega)
  have union_le := (card_union_le low high).trans
    (Nat.add_le_add (hlo.trans size_triangle) (hhi.trans size_triangle))
  apply le_trans _ union_le
  apply card_le_card
  intro k hk
  rcases bad_outside k (mem_filter.mp hk).2 with h | h
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)

end Example14
end
end DEPIR
