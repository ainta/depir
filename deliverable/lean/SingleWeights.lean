import SingleCode

/-! Part 4. Split each exact local derivative into the selected row
and a residual in the common small row space. At orders above t use
the dense formula immediately. -/
open Finset
namespace DEPIR.Single
noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {q t : ℕ} [NeZero q]
  (G : Form q t F) (hq : Fintype.card F = q)

def dense (a : ℕ) (z : F) := Classical.choose (synth hq (deriv q a z))

omit [DecidableEq F] in
lemma dense_spec (a : ℕ) (z : F) (k : ZMod q) :
    (∑ y, ev y k * dense hq a z y) = deriv q a z k :=
  Classical.choose_spec (synth hq (deriv q a z)) k

def first (a : ℕ) (z y : F) : F :=
  if a=0 then if y=z then 1 else 0
  else if a ≤ t then if y-z ∈ G.Y then G.c a (y-z) else 0
  else dense hq a z y

def wgt (a : ℕ) (z : F) (b : Bool) (y : F) :=
  if b then dense hq a z y - first G hq a z y else first G hq a z y

def act (a : ℕ) (z : F) (b : Bool) (k : ZMod q) := ∑ y, ev y k * wgt G hq a z b y

theorem total (a : ℕ) (z : F) (k : ZMod q) :
    (∑ b, act G hq a z b k) = deriv q a z k := by
  rw [Fintype.sum_bool]
  simp only [act,wgt,if_true,Bool.false_eq_true,if_false,mul_sub,sum_sub_distrib]
  rw [sub_add_cancel,dense_spec]

lemma act_zero (z : F) (k : ZMod q) : act G hq 0 z false k = deriv q 0 z k := by
  simp [act,wgt,first,deriv,ev]

lemma act_approx {a : ℕ} (ha : 0 < a) (ha' : a ≤ t) (z : F) (k : ZMod q) :
    act G hq a z false k = ∑ y ∈ G.Y, G.c a y * ev (z+y) k := by
  unfold act
  rw [← Equiv.sum_comp (Equiv.addLeft z) (fun y => ev y k * wgt G hq a z false y)]
  simp only [Equiv.coe_addLeft,wgt,first,Bool.false_eq_true,if_false,
    ha.ne',ha',if_true,add_sub_cancel_left,mul_ite,mul_zero]
  rw [← sum_filter]
  simp only [filter_mem_eq_inter,univ_inter]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem residual (a : ℕ) (z : F) : act G hq a z true ∈ G.U := by
  have h (k : ZMod q) : act G hq a z true k =
      deriv q a z k - act G hq a z false k := by
    have e := total G hq a z k
    rw [Fintype.sum_bool] at e
    exact eq_sub_of_add_eq e
  by_cases h0 : a = 0
  · subst a
    have he : act G hq 0 z true = 0 := by
      funext k
      rw [h,act_zero,sub_self]
      rfl
    rw [he]
    exact G.U.zero_mem
  by_cases ha : a ≤ t
  · have he : act G hq a z true = (delta q a G.Y (G.c a)).row z := by
      funext k
      rw [h,act_approx G hq (Nat.pos_of_ne_zero h0) ha]
      rfl
    rw [he]
    exact G.rows a (Nat.pos_of_ne_zero h0) ha z
  have he : act G hq a z true = 0 := by
    funext k
    simp [act,wgt,first,h0,ha]
  rw [he]
  exact G.U.zero_mem

def outside (z y : F) := if y-z ∈ insert 0 G.Y then 0 else 1

theorem local_cost (a : ℕ) (z y : F) (b : Bool) (hw : wgt G hq a z b y ≠ 0) :
    t * outside G z y ≤ t * b.toNat + a := by
  unfold outside
  split
  · simp
  next hn =>
    cases b
    · have h : t < a := by
        by_contra! he
        have hy : y ≠ z := by
          intro h1
          apply hn
          simp [h1]
        have hx : y-z ∉ G.Y := fun h1 => hn (mem_insert_of_mem h1)
        exact hw (by simp [wgt,first,he,hy,hx])
      simpa using h.le
    · simp

end
end DEPIR.Single
