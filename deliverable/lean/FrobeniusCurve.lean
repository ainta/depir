import DigitSum
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! Construct the polynomial curve for low-weight Hasse moments. Each
coordinate is a Lagrange polynomial on a rotated conjugate orbit. -/
open Finset Polynomial
namespace DEPIR.Binary
noncomputable section

variable {F : Type*} [Field F]

lemma primitive (F : Type*) [Field F] [Fintype F] :
    ∃ g : F, IsPrimitiveRoot g (Fintype.card F-1) := by
  classical
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  rw [Nat.card_eq_fintype_card, Fintype.card_units] at hg
  exact ⟨g,IsPrimitiveRoot.coe_units_iff.mpr (hg ▸ IsPrimitiveRoot.orderOf g)⟩

variable {t Q : ℕ} {τ : F}

def orbit (τ : F) (Q i j : ℕ) := (τ^(Q^j))^(Q^i)

def curve (τ : F) (Q t i : ℕ) : F[X] :=
  Lagrange.basis (range t) (orbit τ Q i) 0

lemma orbit_le (hQ : 2 < Q) (j : ℕ) (hj : j < t) : Q^j < Q^t-1 := by
  have he := Nat.pow_le_pow_right (by omega : 0<Q) hj
  rw [pow_succ] at he
  have hc : 0 < Q^j := by positivity
  have hd := Nat.mul_le_mul_left (Q^j) (show 3≤Q by omega)
  omega

lemma orbit_inj (hQ : 2 < Q) (hτ : IsPrimitiveRoot τ (Q^t-1)) :
    Set.InjOn (orbit τ Q 0) ↑(range t) := by
  intro i hi j hj he
  simp only [orbit,pow_zero,pow_one] at he
  have hv := hτ.pow_inj (orbit_le hQ i (mem_range.mp hi)) (orbit_le hQ j (mem_range.mp hj)) he
  exact (Nat.pow_right_injective (show 2≤Q by omega)) hv

lemma curve_degree (τ : F) (Q t i : ℕ) :
    (curve τ Q t i).natDegree ≤ t-1 := by
  by_cases ht : t=0
  · simp [ht,curve]
  unfold curve Lagrange.basis
  apply le_trans (natDegree_prod_le _ _)
  have h : ((range t).erase 0).card = t-1 := by
    rw [card_erase_of_mem (mem_range.mpr (by omega : 0<t)),card_range]
  calc
    _ ≤ ∑ _j ∈ (range t).erase 0, (1:ℕ) := by
      apply sum_le_sum
      intro j _
      by_cases he : orbit τ Q i 0 = orbit τ Q i j
      · rw [he,Lagrange.natDegree_basisDivisor_self]; decide
      rw [Lagrange.natDegree_basisDivisor_of_ne he]
    _ = t-1 := by simp [h]

lemma curve_start (ht : 0<t) (hQ : 2 < Q) (hτ : IsPrimitiveRoot τ (Q^t-1)) :
    (curve τ Q t 0).eval τ = 1 := by
  simpa only [curve,orbit,pow_zero,pow_one] using
    (Lagrange.eval_basis_self (orbit_inj hQ hτ) (mem_range.mpr ht))

variable [Fintype F]
lemma curve_end (ht : 0<t) (hQ : 2 < Q) (hτ : IsPrimitiveRoot τ (Q^t-1))
    (hq : Fintype.card F = Q^t) :
    (curve τ Q t t).eval τ = 1 := by
  have he : orbit τ Q t = orbit τ Q 0 := by
    funext i
    unfold orbit
    rw [← hq,FiniteField.pow_card,pow_zero,pow_one]
  unfold curve
  rw [he]
  exact curve_start ht hQ hτ

lemma curve_mid (hq : Fintype.card F = Q^t) (τ : F) (i : ℕ) (hi : 0 < i) (ht : i < t) :
    (curve τ Q t i).eval τ = 0 := by
  have he : orbit τ Q i (t-i) = τ := by
    rw [orbit,← pow_mul,← pow_add,Nat.sub_add_cancel ht.le, ← hq, FiniteField.pow_card]
  have h := Lagrange.eval_basis_of_ne (v:=orbit τ Q i) (s:=range t) (i:=0) (j:=t-i)
      (by omega) (mem_range.mpr (by omega))
  rwa [he] at h

omit [Fintype F] in
lemma pow_fixed {x : F} (h : x^Q=x) (i : ℕ) : x^(Q^i)=x := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ,pow_mul,ih,h]

omit [Fintype F] in
lemma curve_nodes [CharP F 2] (τ c : F) (b t i : ℕ) (hc : c^(2^b)=c) :
    (curve τ (2^b) t i).eval c = ((curve τ (2^b) t 0).eval c)^((2^b)^i) := by
  unfold curve Lagrange.basis
  rw [eval_prod,eval_prod,← prod_pow]
  apply prod_congr rfl
  intro j _
  simp only [Lagrange.basisDivisor,eval_C_mul,eval_sub,eval_X,eval_C,orbit,pow_zero,pow_one,
    mul_pow,inv_pow]
  rw [← pow_mul 2 b i,sub_pow_char_pow _ _ (b*i) (p:=2),
      sub_pow_char_pow _ _ (b*i) (p:=2),pow_mul 2 b i,pow_fixed hc i]

end
end DEPIR.Binary

