import Encoding

/-! A finite, perfectly correct and private block at q=2^14. The client
is specified by choosing the interpolating polynomial. All data-dependent
inputs to the client are restricted to the permitted probe positions.
The operational time bounds, bit grouping and sharding are in the paper. -/

open Finset Polynomial
namespace DEPIR.Example14
noncomputable section

variable {F I : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype I] [DecidableEq I]

def labels (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Finset F :=
  univ.erase 0

lemma size_labels (hq : Fintype.card F = 16383+1) : (labels F).card = 16383 := by
  rw [labels, card_erase_of_mem (mem_univ _), card_univ, hq]

def center (z : I → F) : I → Fˣ := fun i =>
  if h : z i = 0 then 1 else Units.mk0 (z i) h

def tapePoint (v : I → Fˣ) : I → F := fun i => v i

def orderCap (I F : Type*) [Fintype I] [Field F] [Fintype F] [DecidableEq F] :=
  radius I (8192 * Fintype.card I) 2 (labels F)
def errorCap (I : Type*) [Fintype I] := 1001 * Fintype.card I / 4000

def probes (hq : Fintype.card F = 16383+1) (z : I → F) : Finset (I → Fˣ) :=
  permitted (fun i => (fullCycle F hq).toll (split F) (z i) (center z i))
    (orderCap I F) (errorCap I)

set_option exponentiation.threshold 10000 in
theorem size_probes (hq : Fintype.card F = 16383+1) (z : I → F) :
    (probes hq z).card ^ 10000 ≤ (16383:ℕ)^(4999*Fintype.card I) :=
  certified hq (labels F) (size_labels hq) z (center z)

omit [Fintype I] [DecidableEq I] in
theorem private_queries (v w : I → Fˣ) (t : F) (ht : t ∈ labels F) :
    ∃ π : Equiv.Perm (I → F), ∀ r,
      atNode (tapePoint v) r t = atNode (tapePoint w) (π r) t :=
  privacy _ _ t (mem_erase.mp ht).1

/-- A server returns just its list of stored values. -/
def reply (hq : Fintype.card F = 16383+1) (A : (I → Fˣ) → F) (z : I → F) :
    (probes hq z) → F := fun y => A y.val

abbrev Transcript (hq : Fintype.card F = 16383+1) (u r : I → F) :=
  (t : labels F) → (probes hq (atNode u r t.val)) → F

def opened (hq : Fintype.card F = 16383+1) {z : I → F} (a : probes hq z → F) :
    (I → Fˣ) → F := fun y => if h : y ∈ probes hq z then a ⟨y,h⟩ else 0

def consistent (hq : Fintype.card F = 16383+1) (u r : I → F) (a : Transcript hq u r)
    (p : F[X]) : Prop :=
  p.natDegree ≤ 8192 * Fintype.card I ∧
  ∀ t : labels F, ∀ j < lengths u r (orderCap I F) 2 t,
    (taylor t.val p).coeff j =
      (fullCycle F hq).recovered (split F) 1 (orderCap I F) (errorCap I) j
        (atNode u r t.val) r (center (atNode u r t.val)) (opened hq (a t))

def client (hq : Fintype.card F = 16383+1) (u r : I → F) (a : Transcript hq u r) : F :=
  (Classical.epsilon (consistent hq u r a)).eval 0

lemma restrict (hq : Fintype.card F = 16383+1) (A : (I → Fˣ) → F)
    (z r : I → F) (j : ℕ) :
    (fullCycle F hq).recovered (split F) 1 (orderCap I F) (errorCap I) j
      z r (center z) (opened hq (reply hq A z)) =
    (fullCycle F hq).recovered (split F) 1 (orderCap I F) (errorCap I) j
      z r (center z) A := by
  unfold Cycle.recovered
  apply sum_congr rfl
  intro _ _
  apply sum_congr rfl
  intro y hy
  have hm : y ∈ probes hq z := hy
  simp only [opened, hm, dite_true, reply]

/-- The complete statement for the data symbols of a block. There is
a fixed family of target points. For every payload a
single table suffices, with correct retrieval on all inputs and tapes. -/
theorem correct (hq : Fintype.card F = 16383+1) (I : Type*) [Fintype I] [DecidableEq I] :
    ∃ v : Fin (expOK F I).card → (I → Fˣ), Function.Injective v ∧
      ∀ db : Fin (expOK F I).card → F, ∃ A : (I → Fˣ) → F, ∀ i r,
        client hq (tapePoint (v i)) r
          (fun t => reply hq A (atNode (tapePoint (v i)) r t.val)) = db i := by
  let S := expOK F I
  let G := fullCycle F hq
  obtain ⟨v, hv, hi⟩ := G.information_set S
  refine ⟨v, hv, ?_⟩
  intro db
  obtain ⟨c, hc⟩ := hi db
  let A := grid G.ev S c
  refine ⟨A, ?_⟩
  intro i r
  let u := tapePoint (v i)
  have hT : (labels F).Nonempty := card_pos.mp (by rw [size_labels hq]; decide)
  have hb : ∀ k ∈ S, ones ((split F).bad ∘ k) ≤ errorCap I :=
    fun _ hk => (mem_filter.mp hk).2.2
  have hd : ∀ k ∈ S, (∑ i, (k i).val) ≤ 8192 * Fintype.card I :=
    fun _ hk => (mem_filter.mp hk).2.1
  have hu : ∀ i, u i ≠ 0 := fun l => (v i l).ne_zero
  have htv : ∀ l, G.χ (v i l) = u l ^ 1 := by intro l; rw [pow_one]; rfl
  have hx (t : F) (_ht : t ∈ labels F) (l : I) (hl : atNode u r t l ≠ 0) :
      G.χ (center (atNode u r t) l) = atNode u r t l ^ 1 := by
    simp only [center, hl, dite_false, pow_one]
    rfl
  have h := G.block (split F) S c 1 (8192*Fintype.card I) (errorCap I)
    (labels F) hT hb hd u r hu (v i) htv _ hx
  simp only [one_mul] at h
  let a : Transcript hq u r := fun t => reply hq A (atNode u r t.val)
  have hex : ∃ p, consistent hq u r a p := by
    refine ⟨along 1 u r S c, h.1.1, ?_⟩
    intro t j hj
    unfold a
    rw [restrict]
    exact h.1.2 _ t.property _ hj
  have he := Classical.epsilon_spec hex
  rw [← hc i]
  apply h.2 (Classical.epsilon (consistent hq u r a))
  refine ⟨he.1, ?_⟩
  intro t ht j hj
  have hh := he.2 ⟨t,ht⟩ j hj
  unfold a at hh
  rw [restrict] at hh
  exact hh

end
end DEPIR.Example14

