import MultiRows

/-! Use a single low-dimensional space per level and allow any mix
of the small orders at that level. The rate estimate is simultaneous. -/
open Finset Module
namespace DEPIR.Multi
noncomputable section

variable {F I : Type*} [Field F] [Fintype I] [DecidableEq I] {q t L : ℕ} [NeZero q]
    (G : Form q t L F)

def valid (A : (I → ZMod q) → F) :=
  ∀ l : Fin L, ∀ s : Finset I, 2*Fintype.card I < 4^l.val * s.card →
    ∀ w : I → ZMod q → F, (∀ i ∈ s, w i ∈ (G l).U) → Stage.contract A w = 0

lemma range_le {t L : ℕ} (ht : t = 2^L) (l : Fin L) : 4^l.val ≤ size t := by
  rw [scale]
  have hh : (2:ℕ)^l.val ≤ t :=
    ht.symm ▸ Nat.pow_le_pow_right (by decide) l.isLt.le
  apply (Nat.pow_le_pow_left hh 2).trans
  have : width t < size t := Nat.lt_two_pow_self
  unfold width at this
  omega

theorem high_rate (G : Form (size t) t L F) (ht : t = 2^L)
    (I : Type*) [Fintype I] [DecidableEq I] :
    ∃ W : Submodule F ((I → ZMod (size t)) → F),
      (size t ^ Fintype.card I - finrank F W) * Fintype.card I ≤
        size t ^ Fintype.card I * (t*size t)^2 ∧ ∀ A ∈ W, valid G A := by
  obtain ⟨W,hW,H⟩ := Stage.joint I (fun l => (G l).U) 1
  refine ⟨W,?_,?_⟩
  · simp only [Fintype.card_fin,Fintype.card_fun,ZMod.card,one_mul] at hW
    apply hW.trans
    have hLt : L ≤ t^2 := by
      apply le_trans _ (Nat.le_self_pow (by decide : 2 ≠ 0) t)
      rw [ht]
      exact Nat.lt_two_pow_self.le
    rw [mul_pow]
    calc
      _ ≤ t^2 * (size t ^ Fintype.card I * size t ^ 2) :=
        Nat.mul_le_mul_right _ hLt
      _ = _ := by ring
  intro A hA l s hs w hw
  apply H A hA l s _ w hw
  unfold Stage.excess
  rw [ZMod.card,one_mul,one_mul]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (4 : ℕ)^l.val by positivity)
  rw [mul_add, ← mul_assoc]
  calc
    _ ≤ size t * Fintype.card I + size t * Fintype.card I :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (range_le ht l))
        (Nat.mul_le_mul_right _ (G l).dim)
    _ = size t * (2 * Fintype.card I) := by ring
    _ ≤ size t * (4^l.val * s.card) := Nat.mul_le_mul_left _ hs.le
    _ = _ := by ring

theorem payload [Fintype F] (hq : Fintype.card F = size t)
    (G : Form (size t) t L F) (ht : t = 2^L) (I : Type*) [Fintype I] [DecidableEq I] :
    ∃ (D : ℕ) (p : Fin D → I → F), Function.Injective p ∧
      (size t ^ Fintype.card I - D) * Fintype.card I ≤
        size t ^ Fintype.card I * (t*size t)^2 ∧
      ∀ db : Fin D → F, ∃ A, valid G A ∧ ∀ i, Single.table (size t) F I A (p i) = db i := by
  obtain ⟨W,hW,hw⟩ := high_rate G ht I
  obtain ⟨p,hp,hdb⟩ := Single.systematic ((Single.table (size t) F I).comp W.subtype)
    ((Single.injective hq).comp Subtype.val_injective)
  refine ⟨_,p,hp,hW,?_⟩
  intro db
  obtain ⟨a,ha⟩ := hdb db
  exact ⟨a.val,hw a.val a.property,ha⟩

end
end DEPIR.Multi

