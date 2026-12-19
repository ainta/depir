import MultiCode

/-! Staged approximations in the evaluation basis and their action
on monomials. No data-dependent choice of addresses is made. -/
open Finset
namespace DEPIR.Multi
noncomputable section

variable {F I : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]
  {q t L : ℕ} [NeZero q] (G : Form q t L F) (hq : Fintype.card F = q)

def small (l : Fin L) (a : ℕ) (z y : F) : F :=
  if a=0 then if y=z then 1 else 0
  else if a ≤ 4^l.val then if y-z ∈ (G l).Y then (G l).c a (y-z) else 0
  else 0

def approx (x : I → F) (a : I → ℕ) (i : I) (j : ℕ) (y : F) : F :=
  match j with
  | 0 => 0
  | d+1 => if hl : d < L then small G ⟨d,hl⟩ (a i) (x i) y
           else Single.dense hq (a i) (x i) y

def inside (z : F) (l : ℕ) (y : F) : Prop :=
  y=z ∨ ∃ d : Fin L, d.val ≤ l ∧ y-z ∈ (G d).Y

def allHits (I : Type*) : Unit → I → Prop := fun _ _ => True

def caps (I : Type*) [Fintype I] : Unit → ℕ → ℕ :=
  fun _ l => 3 * Fintype.card I / 4^l

def addr (x : I → F) :=
  Stage.readLimits (allHits I) (caps I) (fun i => inside G (x i)) L

omit [Fintype I] [DecidableEq I] in
lemma approx_end (x : I → F) (a : I → ℕ) (i : I) (y : F) :
    approx G hq x a i (L+1) y = Single.dense hq (a i) (x i) y := by
  simp [approx]

omit [Fintype I] [DecidableEq I] in
lemma supports (x : I → F) (a : I → ℕ) (i : I) {l d : ℕ}
    (hl : l < L) (hd : d ≤ l) (y : F) (h : Stage.diff (approx G hq x a) i d y ≠ 0) :
    inside G (x i) l y := by
  by_contra hn
  have hn' : y ≠ x i := fun h => hn (Or.inl h)
  have hz (j : ℕ) (hj : j ≤ l) : approx G hq x a i (j+1) y = 0 := by
    have hj' := lt_of_le_of_lt hj hl
    have hh : y-x i ∉ (G ⟨j,hj'⟩).Y := fun he => hn (Or.inr ⟨⟨j,hj'⟩,hj,he⟩)
    simp [approx,hj',small,hn',hh]
  apply h
  rw [Stage.diff,hz d hd]
  cases d with
  | zero => simp [approx]
  | succ d => rw [hz d (by omega),sub_zero]

def rowAct (q : ℕ) [NeZero q] (w : F → F) (k : ZMod q) :=
  ∑ y, Single.ev y k * w y

omit [Fintype I] [DecidableEq I] in
lemma residual (x : I → F) (a : I → ℕ) (i : I) (l : Fin L)
    (ha : a i ≤ 4^l.val) (v : F → F)
    (hv : ∀ y, v y = approx G hq x a i (L+1) y - approx G hq x a i (l.val+1) y) :
    rowAct q v ∈ (G l).U := by
  have he (k : ZMod q) : rowAct q v k =
      Single.deriv q (a i) (x i) k - rowAct q (small G l (a i) (x i)) k := by
    unfold rowAct
    simp_rw [hv,approx_end,approx,dif_pos l.isLt,mul_sub,sum_sub_distrib,Single.dense_spec]
  by_cases h : a i = 0
  · have h0 : rowAct q v = 0 := by
      funext k
      rw [he]
      simp [h,rowAct,small,Single.ev,Single.deriv]
    rw [h0]
    exact (G l).U.zero_mem
  have hd : rowAct q v = (Single.delta q (a i) (G l).Y ((G l).c (a i))).row (x i) := by
    funext k
    rw [he]
    change _ = Single.deriv q (a i) (x i) k -
      ∑ y ∈ (G l).Y, (G l).c (a i) y * Single.ev (x i+y) k
    congr 1
    unfold rowAct
    rw [← Equiv.sum_comp (Equiv.addLeft (x i))
      (fun y => Single.ev y k * small G l (a i) (x i) y)]
    simp only [Equiv.coe_addLeft,small,h,if_false,ha,if_true,add_sub_cancel_left,mul_ite,mul_zero]
    rw [← sum_filter]
    simp only [filter_mem_eq_inter,univ_inter]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [hd]
  exact (G l).rows (a i) (Nat.pos_of_ne_zero h) ha (x i)

omit [DecidableEq F] in
lemma evaluate (A : (I → ZMod q) → F) (v : I → F → F) :
    Stage.contract (Single.table q F I A) v =
    Stage.contract A (fun i => rowAct q (v i)) := by
  change Stage.contract (grid Single.ev univ A) v = _
  unfold Stage.contract grid rowAct
  simp_rw [sum_mul, mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [← mul_sum]
  simp_rw [← prod_mul_distrib]
  rw [← prod_of_sums (fun i y => Single.ev y (k i) * v i y)]

end
end DEPIR.Multi

