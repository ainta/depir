import SmallRows

/-! Part 3. Arbitrary information symbols in the selected space of
polynomial coefficients, and the high-rate code for one scale. -/
open Finset Module
namespace DEPIR.Single
noncomputable section

variable {F K : Type*} [Field F] [Fintype K]

/-- Every injective linear encoding has an information set of full
dimension. We choose it once for all inputs. -/
theorem systematic {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (T : V →ₗ[F] (K → F)) (hT : Function.Injective T) :
    ∃ p : Fin (finrank F V) → K, Function.Injective p ∧
      ∀ db : Fin (finrank F V) → F, ∃ v, ∀ i, T v (p i) = db i := by
  classical
  let b := finBasis F V
  let M : Matrix K (Fin (finrank F V)) F := Matrix.of fun k j => T (b j) k
  have hm (x : Fin (finrank F V) → F) :
      M.mulVecLin x = T (b.equivFun.symm x) := by
    rw [Basis.equivFun_symm_apply,map_sum]
    funext k
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
      map_smul,Pi.smul_apply,smul_eq_mul,M,Matrix.of_apply]
    exact sum_congr rfl fun j _ => mul_comm _ _
  have hinj : Function.Injective M.mulVecLin := by
    intro x y he
    rw [hm,hm] at he
    exact b.equivFun.symm.injective (hT he)
  have hs : Submodule.span F (Set.range M.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_row]
    exact LinearMap.finrank_range_of_inj hinj
  obtain ⟨ι,a,ha,hspan,hi⟩ := exists_linearIndependent' F M.row
  let B := Basis.mk hi (hspan.symm ▸ hs.ge)
  let _ := Fintype.ofInjective a ha
  have hι : Fintype.card ι = finrank F V := by
    rw [← finrank_eq_card_basis B,finrank_pi,Fintype.card_fin]
  let e := (Fintype.equivFinOfCardEq hι).symm
  refine ⟨a ∘ e,ha.comp e.injective,?_⟩
  intro db
  let L : (Fin (finrank F V) → F) →ₗ[F] F := B.constr F (db ∘ e.symm)
  let x := fun j => L (Pi.basisFun F (Fin (finrank F V)) j)
  refine ⟨b.equivFun.symm x,?_⟩
  intro i
  have hL : L (M.row (a (e i))) = db i := by
    have hb : B (e i) = M.row (a (e i)) := by
      change Basis.mk _ _ (e i) = _
      rw [Basis.coe_mk]
      rfl
    rw [← hb]
    exact (B.constr_basis F _ (e i)).trans (by simp)
  rw [← hm,← hL]
  conv_rhs => rw [← (Pi.basisFun F (Fin (finrank F V))).sum_repr (M.row (a (e i)))]
  simp only [map_sum,map_smul,Pi.basisFun_repr,smul_eq_mul]
  rfl

variable {q t : ℕ} [NeZero q] {I : Type*} [Fintype I] [DecidableEq I]

def table (q : ℕ) [NeZero q] (F I : Type*) [Field F] [Fintype I] [DecidableEq I] :
    ((I → ZMod q) → F) →ₗ[F] ((I → F) → F) where
  toFun c := grid ev univ c
  map_add' c d := by
    ext y
    simp only [grid,Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' r c := by
    ext y
    simp only [grid,RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum]

theorem injective [Fintype F] (hq : Fintype.card F = q) :
    Function.Injective (table q F I) := by
  classical
  intro c d he
  funext k
  choose w hw using fun i => synth hq (fun l => if l = k i then (1:F) else 0)
  have extract (v : (I → ZMod q) → F) :
      (∑ y : I → F, table q F I v y * ∏ i, w i (y i)) = v k := by
    change (∑ y, grid ev univ v y * ∏ i, w i (y i)) = _
    unfold grid
    simp_rw [sum_mul, mul_assoc]
    rw [sum_comm]
    have hx (l : I → ZMod q) : (∑ y : I → F,
        v l * ((∏ i, ev (y i) (l i)) * ∏ i, w i (y i))) =
        v l * ∏ i, (if l i = k i then (1:F) else 0) := by
      rw [← mul_sum]
      simp_rw [← prod_mul_distrib]
      rw [← prod_of_sums (fun i y => ev y (l i) * w i y)]
      simp_rw [hw]
    simp_rw [hx]
    rw [sum_eq_single k]
    · simp
    · intro l _ h
      obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      rw [prod_eq_zero (mem_univ i) (if_neg hi),mul_zero]
    simp
  rw [← extract c, ← extract d, he]

 

def cap (I : Type*) [Fintype I] (t : ℕ) := 13 * Fintype.card I / t

def valid (G : Form q t F) (A : (I → ZMod q) → F) :=
  ∀ (s : Finset I), cap I t < s.card → ∀ w : I → ZMod q → F,
    (∀ i ∈ s, w i ∈ G.U) → Stage.contract A w = 0

theorem high_rate (G : Form q t F) (ht : 0 < t) (I : Type*)
    [Fintype I] [DecidableEq I] :
    ∃ W : Submodule F ((I → ZMod q) → F),
      (q ^ Fintype.card I - finrank F W) * Fintype.card I ≤
        q ^ Fintype.card I * (t*q)^2 ∧ ∀ A ∈ W, valid G A := by
  obtain ⟨W,hW,H⟩ := Stage.joint I (fun _ : Unit => G.U) t
  refine ⟨W,?_,?_⟩
  · simpa only [Fintype.card_unit,one_mul,Fintype.card_fun,ZMod.card] using hW
  intro A hA s hs w hw
  apply H A hA () s _ w hw
  rw [cap,Nat.div_lt_iff_lt_mul ht] at hs
  unfold Stage.excess
  rw [ZMod.card]
  calc
    _ ≤ q * Fintype.card I + 12*q*Fintype.card I := by
      rw [← Nat.mul_assoc]
      exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (NeZero.pos _))
        (Nat.mul_le_mul_right _ G.dim)
    _ = q * (13 * Fintype.card I) := by ring
    _ ≤ q * (s.card*t) := Nat.mul_le_mul_left _ hs.le
    _ = _ := by ring

theorem payload [Fintype F] (hq : Fintype.card F = q)
    (G : Form q t F) (ht : 0 < t) (I : Type*) [Fintype I] [DecidableEq I] :
    ∃ (D : ℕ) (p : Fin D → I → F), Function.Injective p ∧
      (q ^ Fintype.card I - D) * Fintype.card I ≤ q ^ Fintype.card I * (t*q)^2 ∧
      ∀ db : Fin D → F, ∃ A, valid G A ∧ ∀ i, table q F I A (p i) = db i := by
  obtain ⟨W,hW,hw⟩ := high_rate G ht I
  obtain ⟨p,hp,hdb⟩ := systematic ((table q F I).comp W.subtype)
    ((injective hq).comp Subtype.val_injective)
  refine ⟨_,p,hp,hW,?_⟩
  intro db
  obtain ⟨a,ha⟩ := hdb db
  exact ⟨a.val,hw a.val a.property,ha⟩

end
end DEPIR.Single
