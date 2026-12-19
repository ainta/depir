import EvalMatrix

/-! Part 2. One scale, with extension degree t, b = 2 t²
and q = 2^(bt). The row spaces of the errors at all orders 1..t
fit in a subspace of dimension at most 12 q / t. -/
open Finset Module
namespace DEPIR.Single
noncomputable section

abbrev width (t : ℕ) := 2*t^2*t
abbrev size (t : ℕ) := 2 ^ width t

variable {F : Type*} [Field F] {q : ℕ} [NeZero q]

structure Form (q t : ℕ) [NeZero q] (F : Type*) [Field F] where
  Y : Finset F
  c : ℕ → F → F
  U : Submodule F (ZMod q → F)
  small : Y.card ≤ 2^(4*t^2)
  dim : t * finrank F U ≤ 12 * q
  rows : ∀ a, 0 < a → a ≤ t → ∀ z, (delta q a Y (c a)).row z ∈ U

lemma dim_sum {J : Type*} (s : Finset J) (U : J → Submodule F (ZMod q → F)) :
    finrank F ↥(s.sup U) ≤ ∑ a ∈ s, finrank F (U a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sup_insert, sum_insert hi]
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ih _)

lemma small_exp {h x : ℕ} (hh : 0 < h) (hx : x ≤ h) :
    2^h * x < 2^(2*h)-1 := by
  have h1 : h+1 ≤ 2^h := Nat.lt_two_pow_self
  have h2 := Nat.mul_le_mul_left (2^h) ((Nat.add_le_add_right hx 1).trans h1)
  rw [Nat.mul_add, Nat.mul_one] at h2
  rw [two_mul,pow_add]
  omega

lemma dim_rank {t k : ℕ} (ht : 0 < t)
    (hk : k * (t^2+1)^4 ≤ size t * (3 * (width t)^2)) :
    t * (t * k) ≤ 12 * size t := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < t^6 by positivity)
  calc
    _ = k * (t^2)^4 := by ring
    _ ≤ k * (t^2+1)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ ≤ _ := hk
    _ = _ := by unfold width; ring

theorem forms (F : Type*) [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (t : ℕ) (ht : 0 < t) (hq : Fintype.card F = size t) :
    Nonempty (Form (size t) t F) := by
  have hh : 0 < t^2 := by positivity
  have hsmall := small_exp hh (Nat.le_self_pow (by decide : 2 ≠ 0) t)
  have hlarge := small_exp hh (show t*(t-1) ≤ t^2 by
    rw [sq]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  rw [← Nat.mul_assoc] at hlarge
  obtain ⟨Y,hY,ha⟩ := Binary.sparse_rank F (2*t^2) t (t^2) t ht (by omega)
    (by have : 2*t^2 < 2^(2*t^2) := Nat.lt_two_pow_self; omega) hq hsmall hlarge
  let J := Icc 1 t
  have hJ : J.card = t := by simp [J,Nat.card_Icc]
  have hm (a : ℕ) : ∃ c : F → F, a ∈ J →
      (delta (size t) a Y c).rank * (t^2+1)^4 ≤ size t * (3 * (width t)^2) := by
    by_cases h : a ∈ J
    · obtain ⟨hu,hv⟩ := mem_Icc.mp h
      obtain ⟨c,hc⟩ := ha a hu hv
      exact ⟨c,fun _ => (Nat.mul_le_mul_right _ (rank_delta (width t) a Y c)).trans hc⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose c hc using hm
  let U (a : ℕ) := Submodule.span F (Set.range (delta (size t) a Y (c a)).row)
  refine ⟨⟨Y,c,J.sup U,?_,?_,?_⟩⟩
  · apply hY.trans
    apply le_trans (Nat.pow_le_pow_left (Nat.sub_le _ _) 2)
    rw [← pow_mul, show 2*t^2*2 = 4*t^2 by ring]
  · apply Nat.le_of_mul_le_mul_left _ ht
    calc
      _ ≤ t * (t * ∑ a ∈ J, finrank F (U a)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (dim_sum J U))
      _ = ∑ a ∈ J, t * (t * finrank F (U a)) := by rw [mul_sum,mul_sum]
      _ ≤ ∑ _ ∈ J, 12 * size t := by
        apply sum_le_sum
        intro a ha'
        unfold U
        rw [← Matrix.rank_eq_finrank_span_row]
        exact dim_rank ht (hc a ha')
      _ = _ := by rw [sum_const,smul_eq_mul,hJ]
  intro a ha' ha'' z
  have hsub : U a ≤ J.sup U := Finset.le_sup (mem_Icc.mpr ⟨ha',ha''⟩)
  exact hsub (Submodule.subset_span (Set.mem_range_self z))

end
end DEPIR.Single
