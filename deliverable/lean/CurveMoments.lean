import FrobeniusCurve

/-! Exact moment interpolation on the subfield nodes. We allow one
additional digit at position t to avoid rotating the bits explicitly.
The t-th conjugate is the zeroth one again. -/
open Finset Polynomial
namespace DEPIR.Binary
noncomputable section

variable {F : Type*} [Field F]

def testPoly (τ : F) (b t h j : ℕ) : F[X] :=
  ∏ i ∈ range (t+1), (curve τ (2^b) t i)^(digit b (2^h*j) i)

lemma testDegree (τ : F) {b t h a j : ℕ} (hb : h ≤ b)
    (ha : 0 < a) (hs : 2^h*a < 2^b-1) (hj : j < (2^b)^t)
    (hw : bits (b*t) j ≤ h) (hm : j ≡ a [MOD 2^b-1]) :
    (testPoly τ b t h j).natDegree ≤ 2^h*a*(t-1) := by
  unfold testPoly
  apply le_trans (natDegree_prod_le _ _)
  have he := mass_shift b t h a j hb ha hs hj hw hm
  rw [← he,mass,sum_mul]
  apply sum_le_sum
  intro i _
  exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ (curve_degree _ _ _ _))

lemma testNode [CharP F 2] (τ : F) {b t h j : ℕ} (hb : h ≤ b) (hj : j < (2^b)^t)
    (c : F) (hc : c^(2^b)=c) :
    (testPoly τ b t h j).eval c = (((curve τ (2^b) t 0).eval c)^(2^h))^j := by
  have hq : 2^h*j < (2^b)^(t+1) := by
    rw [pow_succ']
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) hb))
      (Nat.mul_lt_mul_of_pos_left hj (by positivity))
  rw [testPoly,eval_prod,← pow_mul _ (2^h) j,← digit_value b (t+1) (2^h*j) hq,← prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro i _
  rw [eval_pow,curve_nodes _ _ _ _ _ hc,← pow_mul,mul_comm, digit_value _ _ _ hq]

lemma testGoal [Fintype F] {τ : F} {b t h a j : ℕ} (ht : 0<t) (hQ : 2 < 2^b)
    (hτ : IsPrimitiveRoot τ ((2^b)^t-1)) (hq : Fintype.card F = (2^b)^t)
    (hb : h ≤ b) (ha : 0 < a) (hs : 2^h*a < 2^b-1) (hj : j < (2^b)^t)
    (hw : bits (b*t) j ≤ h) (hm : j ≡ a [MOD 2^b-1]) :
    (testPoly τ b t h j).eval τ = if j=a then 1 else 0 := by
  have he := monomial_separation b t h a j ht hb ha hs hj hw hm
  rw [testPoly,eval_prod]
  split
  · next hv =>
    apply prod_eq_one
    intro i hi
    rw [eval_pow]
    by_cases hu : i = 0
    · rw [hu,curve_start ht hQ hτ,one_pow]
    by_cases hl : i = t
    · rw [hl,curve_end ht hQ hτ hq,one_pow]
    have ht' := mem_range.mp hi
    rw [he.mpr hv i (by omega) (by omega),pow_zero]
  · next hv =>
    have hn := mt he.mp hv
    push Not at hn
    obtain ⟨i,hi,hi',hd⟩ := hn
    apply prod_eq_zero (mem_range.mpr (show i < t+1 by omega))
    rw [eval_pow,curve_mid hq _ _ hi hi',zero_pow hd]

variable [DecidableEq F]

def interp (s : Finset F) (τ c : F) := (Lagrange.basis s id c).eval τ

lemma lagrange_sum {s : Finset F} (p : F[X]) (τ : F) (hp : p.natDegree < s.card) :
    (∑ c ∈ s, interp s τ c * p.eval c) = p.eval τ := by
  have hd : p.degree < (s.card : WithBot ℕ) := degree_le_natDegree.trans_lt (by exact_mod_cast hp)
  have he := congrArg (Polynomial.eval τ)
    (Lagrange.eq_interpolate (v:=id) (s:=s) (Set.injOn_id _) hd)
  rw [Lagrange.interpolate_apply,eval_finsetSum] at he
  rw [he]
  apply sum_congr rfl
  intro i _
  rw [eval_C_mul,mul_comm]
  rfl

theorem moment [Fintype F] [CharP F 2] {τ : F} {b t h a j : ℕ} (ht : 0<t)
    (hQ : 2 < 2^b) (hτ : IsPrimitiveRoot τ ((2^b)^t-1))
    (hq : Fintype.card F = (2^b)^t) (hb : h ≤ b)
    (ha : 0 < a) (hs : 2^h*a < 2^b-1) (hj : j < (2^b)^t)
    (hw : bits (b*t) j ≤ h) (hm : j ≡ a [MOD 2^b-1])
    (s : Finset F) (hc : ∀ c ∈ s, c^(2^b) = c) (hl : 2^h*a*(t-1) < s.card) :
    (∑ c ∈ s, interp s τ c * (((curve τ (2^b) t 0).eval c)^(2^h))^j)
    = if j=a then 1 else 0 := by
  rw [← testGoal ht hQ hτ hq hb ha hs hj hw hm,
      ← lagrange_sum _ _ ((testDegree τ hb ha hs hj hw hm).trans_lt hl)]
  apply sum_congr rfl
  intro i hi
  rw [testNode _ hb hj _ (hc i hi)]

end
end DEPIR.Binary

