import BitModel

/-! From one field block to arbitrary bit strings, including all
raw replies and the exact per-server storage and bit-probe bounds. -/
open Finset
namespace DEPIR.Single
open GridRule
noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
  {q t w D n m : ℕ} (G : GridRule q (Fin m) F) (hq : Fintype.card F = q)
  (bits : F ≃ (Fin w → Bool))
  (pos : Fin n ↪ Fin (2*q) × Fin D × Fin w)
  (point : Fin D → Fin m → F)
  (enc : (Fin D → F) → (Fin m → F) → F)

def payloadBits (db : Fin n → Bool) (g : Fin (2*q)) (j : Fin D) :=
  bits.symm (fun b => Function.extend pos db (fun _ => false) (g,j,b))

def layout : BitScheme n where
  Server := Fin (2*q) × ↥(labels F)
  Cell := (Fin m → F) × Fin w
  Query := Fin m → F
  store db k y := bits (enc (payloadBits bits pos db k.1) y.1) y.2
  ask i r k := atNode (point (pos i).2.1) r k.2.val
  read x := G.addr x ×ˢ (univ : Finset (Fin w))
  decode i r answers := bits (client G (point (pos i).2.1) r (fun z y =>
    bits.symm fun b => answers ((pos i).1,z)
      ⟨(y.val,b),mem_product.mpr ⟨y.property,mem_univ _⟩⟩)) (pos i).2.2

theorem packed_correct (he : ∀ db i r, client G (point i) r
      (fun z => reply G (enc db) (atNode (point i) r z.val)) = db i)
    (db : Fin n → Bool) (i : Fin n) (r : Fin m → F) :
    let P := layout G bits pos point enc
    P.decode i r (fun k y => P.store db k y.val) = db i := by
  dsimp only [layout]
  simp only [Equiv.symm_apply_apply]
  have H := he (payloadBits bits pos db (pos i).1) (pos i).2.1 r
  unfold reply at H
  rw [H,payloadBits,Equiv.apply_symm_apply]
  exact pos.injective.extend_apply db (fun _ => false) i

include hq in
theorem packed (hw : 0 < w) (hsize : q = 2^w) (hn : q^m*w ≤ n)
    (hprobes : ∀ x : Fin m → F, (G.addr x).card^t ≤ q^(17 * Fintype.card (Fin m)))
    (he : ∀ db i r, client G (point i) r
      (fun z => reply G (enc db) (atNode (point i) r z.val)) = db i) :
    (layout G bits pos point enc).Good (2*q*(q-1)) w t := by
  have hu : q^m ≤ n := (Nat.le_mul_of_pos_right _ hw).trans hn
  constructor
  · change Fintype.card (Fin (2*q) × ↥(labels F)) = _
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,labels,
      card_erase_of_mem (mem_univ _),card_univ,hq]
  · change Fintype.card ((Fin m → F) × Fin w) ≤ _
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,hq]
    exact hn
  · change ∃ b, Fintype.card (Fin m → F) = 2^b ∧ 2^b ≤ n
    rw [Fintype.card_fun,Fintype.card_fin,hq]
    refine ⟨w*m,?_,?_⟩
    · rw [pow_mul,← hsize]
    rw [pow_mul,← hsize]
    exact hu
  · intro x
    change (G.addr x ×ˢ (univ : Finset (Fin w))).card ^ t ≤ _
    rw [card_product,card_univ,Fintype.card_fin,mul_comm,mul_pow]
    apply Nat.mul_le_mul_left
    have h := hprobes x
    rw [Fintype.card_fin, mul_comm 17, pow_mul] at h
    exact h.trans (Nat.pow_le_pow_left hu 17)
  · exact packed_correct G bits pos point enc he
  intro i j k
  exact privacy (point (pos i).2.1) (point (pos j).2.1) k.2.val
    (mem_erase.mp k.2.property).1

end
end DEPIR.Single
