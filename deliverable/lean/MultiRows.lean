import SingleWeights

/-! Dyadic scales with common row spaces. The parameter t = 2^L
controls the probe exponent. The logarithm of the field size is
8 t². At level l the first 4^l orders are approximated jointly. -/
open Finset Module
namespace DEPIR.Multi
noncomputable section

def width (t : ℕ) := 8*t^2
def size (t : ℕ) := 2 ^ width t

instance (t : ℕ) : NeZero (size t) := ⟨by unfold size; positivity⟩

def price (t l : ℕ) := 16*t*2^l

lemma scale (l : ℕ) : 4^l = (2^l : ℕ)^2 := by rw [← pow_mul,mul_comm,pow_mul];rfl

structure Level (q t l : ℕ) [NeZero q] (F : Type*) [Field F] where
  Y : Finset F
  c : ℕ → F → F
  U : Submodule F (ZMod q → F)
  small : Y.card ≤ 2^price t l
  dim : 4^l * finrank F U ≤ q
  rows : ∀ a, 0 < a → a ≤ 4^l → ∀ z, (Single.delta q a Y (c a)).row z ∈ U

abbrev Form (q t L : ℕ) [NeZero q] (F : Type*) [Field F] :=
    (l : Fin L) → Level q t l.val F

lemma level_rank {t k l : ℕ} (ht : 0 < t)
    (hk : k * (4*t*2^l+1)^4 ≤ size t * (3 * (width t)^2)) :
    4^l * (4^l * k) ≤ size t := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (4*t)^4 by positivity)
  calc
    _ = k * (4*t*2^l)^4 := by rw [scale];ring
    _ ≤ k * (4*t*2^l+1)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ ≤ _ := hk
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      unfold width
      ring_nf
      gcongr
      omega

theorem one_level (F : Type*) [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    {t L : ℕ} (ht : t = 2^L) (hq : Fintype.card F = size t) (l : Fin L) :
    Nonempty (Level (size t) t l.val F) := by
  let h := 4*t*2^l.val
  let d := 2^(L-l.val)
  have ht0 : 0 < t := by rw [ht]; positivity
  have hd : 0 < d := by unfold d; positivity
  have hh : 0 < h := by unfold h; positivity
  have hdt : 2^l.val * d = t := by
    unfold d
    rw [← pow_add, Nat.add_sub_of_le l.isLt.le,← ht]
  have hwd : 2*h*d = width t := by
    unfold h width
    calc
      _ = 8*t*(2^l.val*d) := by ring
      _ = _ := by rw [hdt];ring
  have h1 : 4^l.val * d ≤ h := by
    unfold h
    rw [scale, sq,mul_assoc,hdt, mul_comm (2^l.val)]
    exact Nat.mul_le_mul_right _ (by omega)
  have hs := Single.small_exp hh ((Nat.le_mul_of_pos_right _ hd).trans h1)
  have hl := Single.small_exp hh
    ((Nat.mul_le_mul_left _ (Nat.sub_le d 1)).trans h1)
  rw [← Nat.mul_assoc] at hl
  have hQ : 2 < 2^(2*h) := by
    have : 2*h < 2^(2*h) := Nat.lt_two_pow_self
    omega
  obtain ⟨Y,hY,H⟩ := Binary.sparse_rank F (2*h) d h (4^l.val) hd (by omega)
    hQ (by rw [hwd]; exact hq) hs hl
  rw [hwd] at H
  let J := Icc 1 (4^l.val)
  have hJ : J.card = 4^l.val := by simp [J,Nat.card_Icc]
  have hm (a : ℕ) : ∃ c : F → F, a ∈ J →
      4^l.val * (4^l.val * (Single.delta (size t) a Y c).rank) ≤ size t := by
    by_cases ha : a ∈ J
    · obtain ⟨hu,hv⟩ := mem_Icc.mp ha
      obtain ⟨c,hc⟩ := H a hu hv
      exact ⟨c,fun _ => level_rank ht0
        ((Nat.mul_le_mul_right _ (Single.rank_delta (width t) a Y c)).trans hc)⟩
    exact ⟨0,fun he => (ha he).elim⟩
  choose c hc using hm
  let U (a : ℕ) := Submodule.span F (Set.range (Single.delta (size t) a Y (c a)).row)
  refine ⟨⟨Y,c,J.sup U,?_,?_,?_⟩⟩
  · apply hY.trans
    apply le_trans (Nat.pow_le_pow_left (Nat.sub_le _ _) 2)
    rw [← pow_mul, show 2*h*2 = price t l.val by unfold h price; ring]
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < (4:ℕ)^l.val by positivity)
    calc
      _ ≤ 4^l.val * (4^l.val * ∑ a ∈ J, finrank F (U a)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Single.dim_sum J U))
      _ = ∑ a ∈ J, 4^l.val * (4^l.val * finrank F (U a)) := by rw [mul_sum,mul_sum]
      _ ≤ ∑ _ ∈ J, size t := by
        apply sum_le_sum
        intro a ha'
        unfold U
        rw [← Matrix.rank_eq_finrank_span_row]
        exact hc a ha'
      _ = _ := by rw [sum_const,smul_eq_mul,hJ]
  intro a ha' ha'' z
  have hsub : U a ≤ J.sup U := Finset.le_sup (mem_Icc.mpr ⟨ha',ha''⟩)
  exact hsub (Submodule.subset_span (Set.mem_range_self z))

theorem forms (F : Type*) [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    {t L : ℕ} (ht : t = 2^L) (hq : Fintype.card F = size t) :
    Nonempty (Form (size t) t L F) :=
  ⟨fun l => Classical.choice (one_level F ht hq l)⟩

end
end DEPIR.Multi

