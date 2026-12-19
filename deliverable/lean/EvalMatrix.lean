import SparseMoments
import JointStages
import Mathlib.LinearAlgebra.Vandermonde

/-! A single-scale block theorem, part 1. Convert monomial Hasse
matrices to rows at arbitrary query points. The same univariate
Vandermonde matrix synthesizes any dense row of the decoder. -/
open Finset Matrix
namespace DEPIR.Single
noncomputable section

variable {F : Type*} [Field F] {q : ℕ} [NeZero q]

def ev (z : F) (k : ZMod q) : F := z ^ k.val

def deriv (q : ℕ) [NeZero q] (a : ℕ) (z : F) (k : ZMod q) : F :=
  z ^ (k.val-a) * (k.val.choose a : F)

theorem binomial (z y : F) (k : ZMod q) :
    ev (z+y) k = ∑ j ∈ range q, y^j * deriv q j z k := by
  rw [ev,add_comm,add_pow]
  simp only [deriv,← mul_assoc]
  apply sum_subset (range_mono (show k.val+1 ≤ q from k.val_lt))
  intro j _ hj
  have ht : k.val < j := by simp only [mem_range] at hj; omega
  simp [Nat.choose_eq_zero_of_lt ht]

/-- A dense one-coordinate row for every linear functional. -/
theorem synth [Fintype F] (hq : Fintype.card F = q) (v : ZMod q → F) :
    ∃ w : F → F, ∀ k : ZMod q, ∑ y, ev y k * w y = v k := by
  classical
  let e := Fintype.equivFinOfCardEq hq
  let M := (vandermonde e.symm).transpose
  have hM : IsUnit M.det := by
    rw [isUnit_iff_ne_zero]
    unfold M
    rw [det_transpose, det_vandermonde_ne_zero_iff]
    exact e.symm.injective
  let V : Fin q → F := fun j => v (ZMod.finEquiv q j)
  let w := M⁻¹ *ᵥ V
  have hw : M *ᵥ w = V := by
    unfold w
    rw [mulVec_mulVec,mul_nonsing_inv M hM,one_mulVec]
  refine ⟨fun y => w (e y),?_⟩
  intro k
  let j : Fin q := ⟨k.val,k.val_lt⟩
  have hk : ZMod.finEquiv q j = k := by
    apply ZMod.val_injective
    cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ _ => rfl
  have H := congrFun hw j
  change (∑ i, M j i * w i) = v (ZMod.finEquiv q j) at H
  rw [hk] at H
  rw [← H,← e.sum_comp (fun i => M j i * w i)]
  apply sum_congr rfl
  intro y _
  simp [M,ev,vandermonde_apply,j]

def delta (q : ℕ) [NeZero q] (a : ℕ) (Y : Finset F) (c : F → F) :
    Matrix F (ZMod q) F :=
  Matrix.of fun z k => deriv q a z k - ∑ y ∈ Y, c y * ev (z+y) k

lemma delta_expand [DecidableEq F] (a : ℕ) (Y : Finset F) (c : F → F) (z : F)
    (k : ZMod q) :
    delta q a Y c z k = ∑ j ∈ range q, Binary.error a Y c j * deriv q j z k := by
  rw [delta,Matrix.of_apply]
  simp only [Binary.error,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib]
  rw [sum_ite_eq',binomial_sum]
  split
  · rfl
  next h =>
    have hh : k.val < a := by
      have := k.val_lt
      simp only [mem_range] at h
      omega
    simp [deriv,Nat.choose_eq_zero_of_lt hh]
where
  binomial_sum : (∑ y ∈ Y, c y * ev (z+y) k) =
      ∑ j ∈ range q, (∑ y ∈ Y, c y * y ^ j) * deriv q j z k := by
    simp_rw [binomial,mul_sum]
    rw [sum_comm]
    simp_rw [sum_mul, mul_assoc]

 

theorem rank_delta [Fintype F] [DecidableEq F] (u a : ℕ) (Y : Finset F) (c : F → F) :
    (delta (2^u) a Y c).rank ≤ (Binary.operator u (Binary.error a Y c)).rank := by
  let M : Matrix F (Fin (2^u)) F := Matrix.of fun z i => z^i.val
  let j : ZMod (2^u) → Fin (2^u) := fun k => ⟨k.val,k.val_lt⟩
  let A := Binary.operator u (Binary.error a Y c)
  have he : delta (2^u) a Y c = M * (A.submatrix id j) := by
    ext z k
    rw [delta_expand, Matrix.mul_apply]
    simp only [M,A,j,Matrix.submatrix_apply, Matrix.of_apply, Binary.operator,
       id_eq, mul_sum]
    rw [sum_comm (s := univ)]
    apply sum_congr rfl
    intro d _
    let v : Fin (2^u) := ⟨k.val-d,lt_of_le_of_lt (Nat.sub_le _ _) k.val_lt⟩
    rw [sum_eq_single_of_mem v (mem_univ _)]
    · by_cases h : d ≤ k.val
      · rw [if_pos (show v.val+d=k.val from Nat.sub_add_cancel h)]
        dsimp [deriv,v]
        ring
      · simp [deriv,Nat.choose_eq_zero_of_lt (not_le.mp h)]
    intro i _ h
    have hn : i.val+d ≠ k.val := by
      intro hi
      apply h
      apply Fin.ext
      dsimp [v]
      omega
    rw [if_neg hn,mul_zero]
  rw [he]
  exact (rank_mul_le_right _ _).trans (rank_submatrix_le _ _ _)

end
end DEPIR.Single
