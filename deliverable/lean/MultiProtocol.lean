import MultiVolume
import GridRule

/-! Multiscale field-symbol block. The same GridRule interface
is shared with the simpler one-scale block. -/
open Finset
namespace DEPIR.Multi
noncomputable section

def rule {F I : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype I] [DecidableEq I] {q t L : ℕ} [NeZero q]
    (G : Form q t L F) (hq : Fintype.card F = q) : GridRule q I F :=
  ⟨addr G,charges G hq⟩

/-- End-to-end algebraic family. t = 2^L, q = 2^(8 t²).
The probe count to power t is at most q^(17m), where m = |I|.
The capacity D is at least q^m (1-(t q)^2/m) for positive m.
The final conjunct is the exact privacy permutation at each server. -/
theorem protocol (F : Type*) [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    {t L : ℕ} (ht : t = 2^L) (hq : Fintype.card F = size t)
    (I : Type*) [Fintype I] [DecidableEq I] :
    ∃ (G : Form (size t) t L F) (D : ℕ) (p : Fin D → I → F),
      Function.Injective p ∧
      (size t ^ Fintype.card I - D) * Fintype.card I ≤
         size t ^ Fintype.card I * (t*size t)^2 ∧
      (∀ x : I → F, (addr G x).card ^ t ≤ size t ^ (17*Fintype.card I)) ∧
      (∀ db : Fin D → F, ∃ T : (I → F) → F, ∀ i r,
         GridRule.client (rule G hq) (p i) r (fun z => GridRule.reply (rule G hq) T (atNode (p i) r z.val)) = db i) ∧
      (∀ i j, ∀ z ∈ GridRule.labels F, ∃ π : Equiv.Perm (I → F), ∀ r,
          atNode (p i) r z = atNode (p j) (π r) z) := by
  obtain ⟨G⟩ := forms F ht hq
  obtain ⟨D,p,hp,hD,hdb⟩ := payload hq G ht I
  refine ⟨G,D,p,hp,hD,probe_power G ht hq,?_,?_⟩
  · intro db
    obtain ⟨A,hA,he⟩ := hdb db
    exact ⟨Single.table (size t) F I A, fun i r => (GridRule.block (rule G hq) hq A (p i) r
      (fun z _ hj => coeff_correct G hq A hA _ _ z hj)).trans (he i)⟩
  intro i j z hz
  exact privacy _ _ z (mem_erase.mp hz).1

end
end DEPIR.Multi
