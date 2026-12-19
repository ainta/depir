import Subfield

/-! Complete local symbol result, from just the finite field size,
characteristic and numerical inequalities. The same offsets work
for all the indicated derivative orders. -/
open Finset
namespace DEPIR.Binary
noncomputable section

variable {F : Type*} [Field F] [DecidableEq F] [CharP F 2]

omit [CharP F 2] in
lemma combine {I : Type*} (s : Finset I) (d w : I → F) (j : ℕ) :
    (∑ y ∈ s.image d, (∑ i ∈ s with d i = y, w i)*y^j) =
      ∑ i ∈ s, w i * (d i)^j := by
  have hm : ∀ i ∈ s, d i ∈ s.image d := fun i hi => mem_image_of_mem _ hi
  rw [← sum_fiberwise_of_maps_to hm (fun i => w i * (d i)^j)]
  apply sum_congr rfl
  intro y _
  rw [sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2]

/-- A single small set of shifts interpolates all moments of
binary weight at most h for all the target orders up to A. -/
theorem sparse_moments (F : Type*) [Field F] [DecidableEq F] [CharP F 2] [Fintype F]
    (b t h A : ℕ) (ht : 0 < t) (hb : h ≤ b) (hQ : 2 < 2^b)
    (hq : Fintype.card F = 2^(b*t))
    (hs : 2^h*A < 2^b-1) (hl : 2^h*A*(t-1) < 2^b-1) :
    ∃ Y : Finset F, Y.card ≤ (2^b-1)^2 ∧
      ∀ a : ℕ, 0 < a → a ≤ A → ∃ c : F → F, ∀ j < 2^(b*t), bits (b*t) j ≤ h →
        (∑ y ∈ Y, c y * y^j) = if j=a then 1 else 0 := by
  obtain ⟨τ,hτ⟩ := primitive F
  rw [hq,pow_mul] at hτ
  rw [pow_mul] at hq
  obtain ⟨w,hw⟩ := smaller_root hτ hQ ht
  let s := nodes w (2^b-1)
  let U := s ×ˢ range (2^b-1)
  let θ := fun x => ((curve τ (2^b) t 0).eval x)^(2^h)
  let d : F × ℕ → F := fun p => θ p.1 * w^p.2
  have hc : s.card = 2^b-1 := num_nodes hw
  refine ⟨U.image d,?_,?_⟩
  · apply le_trans card_image_le
    unfold U
    rw [card_product,card_range,hc,sq]
  intro a ha ha'
  have hv := Nat.mul_le_mul_left (2^h) ha'
  let W : F × ℕ → F := fun p => interp s τ p.1 * ((w^a)⁻¹)^p.2
  refine ⟨fun y => ∑ p ∈ U with d p = y, W p, ?_⟩
  intro j hj hj'
  rw [pow_mul] at hj
  rw [combine]
  unfold U
  rw [sum_product]
  have H (x : F) : (∑ i ∈ range (2^b-1), W (x,i)*(d (x,i))^j) =
       interp s τ x * (θ x)^j * (if j ≡ a [MOD 2^b-1] then 1 else 0) :=
    line_sum hw (by omega) (cast_count hQ) a j (interp s τ x) (θ x)
  simp_rw [H]
  rw [← sum_mul]
  by_cases hm : j ≡ a [MOD 2^b-1]
  · rw [if_pos hm,mul_one]
    exact moment ht hQ hτ hq hb ha (hv.trans_lt hs) hj hj' hm s
      (fixed_nodes hw hQ) (hc.symm ▸ (Nat.mul_le_mul_right (t-1) hv).trans_lt hl)
  · have hn : j ≠ a := fun e => hm (e ▸ Nat.ModEq.refl j)
    simp [hm,hn]

/-- A concrete rank guarantee for the difference of the exact
derivative and a weighted sum of translations. The matrix is in
the monomial basis. -/
theorem sparse_rank (F : Type*) [Field F] [DecidableEq F] [CharP F 2] [Fintype F]
    (b t h A : ℕ) (ht : 0 < t) (hb : h ≤ b) (hQ : 2 < 2^b)
    (hq : Fintype.card F = 2^(b*t))
    (hs : 2^h*A < 2^b-1) (hl : 2^h*A*(t-1) < 2^b-1) :
    ∃ Y : Finset F, Y.card ≤ (2^b-1)^2 ∧
      ∀ a : ℕ, 0 < a → a ≤ A → ∃ c : F → F,
        (operator (b*t) (error a Y c)).rank * (h+1)^4 ≤ 2^(b*t) * (3*(b*t)^2) := by
  obtain ⟨Y,hY,H⟩ := sparse_moments F b t h A ht hb hQ hq hs hl
  refine ⟨Y,hY,?_⟩
  intro a ha ha'
  obtain ⟨c,hc⟩ := H a ha ha'
  exact ⟨c,fourth_rank (b*t) (h+1) a Y c (fun j hj h => hc j hj (by omega))⟩

end
end DEPIR.Binary

