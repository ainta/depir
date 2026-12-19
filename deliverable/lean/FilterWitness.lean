import SparseMoments

/-! A joint statement of the finite subfield construction.
The same offsets and weights give low-moment matching, a rank bound,
and the strict bit-weight drop used in Appendix C. -/
namespace DEPIR.Binary
open Finset Matrix

theorem entry_drop {F : Type*} [Field F] [CharP F 2] {u h : ℕ} {c : ℕ → F}
    (hc : ∀ j < 2^u, bits u j ≤ h → c j = 0) (r k : Fin (2^u))
    (hn : operator u c r k ≠ 0) : bits u r.val + h < bits u k.val := by
  rw [operator,of_apply] at hn
  by_contra hle
  apply hn
  apply sum_eq_zero
  intro j hj
  split
  · next he =>
    by_cases ha : (k.val.choose j : F) = 0
    · rw [ha,mul_zero]
    have hd := weight_drop u _ _ ha
    rw [show k.val-j = r.val by omega] at hd
    rw [hc j (mem_range.mp hj) (by omega),zero_mul]
  · rfl

theorem finite_filter (F : Type*) [Field F] [DecidableEq F] [CharP F 2] [Fintype F]
    (b t h A : ℕ) (ht : 0 < t) (hb : h ≤ b) (hQ : 2 < 2^b)
    (hq : Fintype.card F = 2^(b*t))
    (hs : 2^h*A < 2^b-1) (hl : 2^h*A*(t-1) < 2^b-1) :
    ∃ Y : Finset F, Y.card ≤ (2^b-1)^2 ∧
      ∀ a : ℕ, 0 < a → a ≤ A → ∃ c : F → F,
        (∀ j < 2^(b*t), bits (b*t) j ≤ h → (∑ y ∈ Y, c y * y^j) = if j=a then 1 else 0) ∧
        (operator (b*t) (error a Y c)).rank * (h+1)^4 ≤ 2^(b*t) * (3*(b*t)^2) ∧
        ∀ r k, operator (b*t) (error a Y c) r k ≠ 0 →
          bits (b*t) r.val + h < bits (b*t) k.val := by
  obtain ⟨Y,hY,H⟩ := sparse_moments F b t h A ht hb hQ hq hs hl
  refine ⟨Y,hY,?_⟩
  intro a ha ha'
  obtain ⟨c,hc⟩ := H a ha ha'
  refine ⟨c,hc,fourth_rank (b*t) (h+1) a Y c (fun j hj h => hc j hj (by omega)),?_⟩
  apply entry_drop
  intro j hj hh
  rw [error,hc j hj hh,sub_self]

end DEPIR.Binary
