import SingleCode

/-! Joint interface to both additive decoders. The local method
provides a list of addresses together with the coefficients of
the Taylor reconstruction. The client has only the corresponding
replies. Equality of Taylor data implies the requested value. -/
open Finset Polynomial
namespace DEPIR
noncomputable section

structure GridRule (q : ℕ) (I F : Type*) where
  addr : (I → F) → Finset (I → F)
  charges : (I → F) → (I → ℕ) → (I → F) → F

namespace GridRule
open Single

variable {F I : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Fintype I] [DecidableEq I] {q : ℕ} [NeZero q]
  (G : GridRule q I F)

def coeff (x r : I → F) (j : ℕ) (T : (I → F) → F) : F :=
  ∑ a ∈ orders I q 1 j,
    (∑ y ∈ G.addr x, T y * G.charges x a y) * ∏ i, (r i)^(a i)

abbrev labels (F : Type*) [Field F] [Fintype F] [DecidableEq F] :=
  (univ : Finset F).erase 0

def reply (T : (I → F) → F) (x : I → F) : G.addr x → F := fun y => T y.val

abbrev Transcript (u r : I → F) :=
  (z : labels F) → G.addr (atNode u r z.val) → F

def opened {x : I → F} (R : G.addr x → F) (y : I → F) : F :=
  if h : y ∈ G.addr x then R ⟨y,h⟩ else 0

def consistent (u r : I → F) (R : Transcript G u r) (p : F[X]) : Prop :=
  p.natDegree ≤ (q-1) * Fintype.card I ∧
    ∀ z : labels F, ∀ j ≤ Fintype.card I, (taylor z.val p).coeff j =
      coeff G (atNode u r z.val) r j (opened G (R z))

def client (u r : I → F) (R : Transcript G u r) :=
  (Classical.epsilon (consistent G u r R)).eval 0

omit [Fintype F] [NeZero q] in
lemma restrict (T : (I → F) → F) (x r : I → F) (j : ℕ) :
    coeff G x r j (opened G (reply G T x)) = coeff G x r j T := by
  unfold coeff
  apply sum_congr rfl
  intro a _
  congr 1
  apply sum_congr rfl
  intro y hy
  simp only [opened, hy, dite_true, reply]

theorem block (hq : Fintype.card F = q) (A : (I → ZMod q) → F) (u r : I → F)
    (hc : ∀ z : F, ∀ j ≤ Fintype.card I,
      coeff G (atNode u r z) r j (table q F I A) =
        (taylor z (along 1 u r univ A)).coeff j) :
    client G u r (fun z => reply G (table q F I A) (atNode u r z.val)) =
      table q F I A u := by
  let R : Transcript G u r := fun z => reply G (table q F I A) (atNode u r z.val)
  let p := along 1 u r univ A
  have h : consistent G u r R p := by
    constructor
    · have hd (k : I → ZMod q) (_ : k ∈ univ) :
          ∑ i, (k i).val ≤ (q-1) * Fintype.card I := by
        calc
          _ ≤ ∑ _ : I, (q-1) := sum_le_sum fun i _ => Nat.le_sub_one_of_lt (k i).val_lt
          _ = _ := by simp [Nat.mul_comm]
      simpa only [one_mul] using line_degree 1 u r A hd
    intro z j hj
    unfold R
    rw [restrict,hc z.val j hj]
  let p' := Classical.epsilon (consistent G u r R)
  have h' : consistent G u r R p' := Classical.epsilon_spec (show ∃ p, _ from ⟨p,h⟩)
  have hu : p' = p := by
    apply hermite (labels F) (fun _ => Fintype.card I + 1) h'.1 h.1
    · have ho : 1 < q := hq ▸ Fintype.one_lt_card
      rw [sum_const,smul_eq_mul,labels,card_erase_of_mem (mem_univ _),card_univ,hq,
        Nat.mul_add,Nat.mul_one]
      omega
    intro z hz j hj
    exact (h'.2 ⟨z,hz⟩ j (Nat.le_of_lt_succ hj)).trans
      (h.2 ⟨z,hz⟩ j (Nat.le_of_lt_succ hj)).symm
  change p'.eval 0 = grid ev univ A u
  rw [hu]
  unfold p along grid ev
  simp only [eval_finsetSum,eval_mul,eval_C,eval_prod,eval_pow,eval_add,eval_X,
    mul_zero,zero_add,one_mul]

end GridRule
end
end DEPIR
