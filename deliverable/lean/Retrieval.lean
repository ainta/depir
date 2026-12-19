import Line

/-! From the finite formula at one server to the whole block. -/

open Finset Polynomial
namespace DEPIR
noncomputable section

variable {F I Y : Type*} [Field F]

/-- At every nonzero label the message is a permutation of the tape. -/
def queryPerm (u : I → F) (t : F) (ht : t ≠ 0) : Equiv.Perm (I → F) :=
  Equiv.piCongrRight fun i => (Equiv.mulLeft₀ t ht).trans (Equiv.addLeft (u i))

/-- Perfect privacy in the form of a coupling for arbitrary targets. -/
theorem privacy (u v : I → F) (t : F) (ht : t ≠ 0) :
    ∃ π : Equiv.Perm (I → F), ∀ r, atNode u r t = atNode v (π r) t := by
  refine ⟨(queryPerm u t ht).trans (queryPerm v t ht).symm, fun r => ?_⟩
  exact ((queryPerm v t ht).apply_symm_apply (queryPerm u t ht r)).symm

/-- Hasse expansions agree at enough nodes with multiplicity. -/
theorem hermite {p q : F[X]} (T : Finset F) (L : F → ℕ) {D : ℕ}
    (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ D)
    (hn : D < ∑ t ∈ T, L t)
    (hs : ∀ t ∈ T, ∀ j < L t, (taylor t p).coeff j = (taylor t q).coeff j) :
    p = q := by
  classical
  by_contra he
  have hne := sub_ne_zero.mpr he
  have hm : ∀ t ∈ T, L t ≤ Multiset.count t (p-q).roots := by
    intro t ht
    rw [count_roots, le_rootMultiplicity_iff hne]
    have hd : X ^ L t ∣ taylor t (p-q) := by
      apply X_pow_dvd_iff.mpr
      intro j hj
      rw [map_sub, coeff_sub, hs t ht j hj, sub_self]
    obtain ⟨w, hw⟩ := hd
    use taylor (-t) w
    have h := congrArg (taylor (-t)) hw
    rw [taylor_taylor, neg_add_cancel, taylor_zero, taylor_mul,
        taylor_X_pow, map_neg, ← sub_eq_add_neg] at h
    exact h
  have hsum : (∑ t ∈ T, Multiset.count t (p-q).roots) ≤ (p-q).roots.card := by
    let U := T ∪ (p-q).roots.toFinset
    have hu : ∀ a ∈ (p-q).roots, a ∈ U :=
      fun a ha => mem_union_right _ (Multiset.mem_toFinset.mpr ha)
    exact (sum_le_sum_of_subset_of_nonneg (subset_union_left (s₂ := (p-q).roots.toFinset))
      (fun _ _ _ => Nat.zero_le _)).trans (Multiset.sum_count_eq_card hu).le
  exact (not_lt_of_ge ((sum_le_sum hm).trans (hsum.trans
    ((card_roots' _).trans ((natDegree_sub_le p q).trans (max_le hp hq)))))) hn

variable [Fintype I] [DecidableEq F]

def missing (u r : I → F) (t : F) : ℕ :=
  ones (fun i => decide (atNode u r t i = 0))

lemma zero_bound (u r : I → F) (hu : ∀ i, u i ≠ 0) (T : Finset F) :
    ∑ t ∈ T, missing u r t ≤ Fintype.card I := by
  unfold missing ones
  rw [sum_comm]
  calc
    _ ≤ ∑ _i : I, 1 := by
      apply sum_le_sum
      intro i _
      by_cases hr : r i = 0
      · simp [atNode, hr, hu i]
      have hr1 (t : F) : u i + t * r i = 0 → t = -u i / r i := by
        intro ht
        rw [eq_div_iff hr]
        exact (eq_neg_of_add_eq_zero_right ht)
      by_cases hit : -u i / r i ∈ T
      · rw [sum_eq_single_of_mem _ hit]
        · change (decide (atNode u r (-u i / r i) i = 0)).toNat ≤ 1
          cases decide (atNode u r (-u i / r i) i = 0) <;> decide
        intro t _ ht
        have h' : u i + t * r i ≠ 0 := fun h => ht (hr1 t h)
        simp [atNode, h']
      · rw [sum_eq_zero]
        · exact Nat.zero_le _
        intro t ht
        have h' : u i + t * r i ≠ 0 := fun h => hit ((hr1 t h) ▸ ht)
        simp [atNode, h']
    _ = _ := by simp

def radius (I : Type*) [Fintype I] (D P : ℕ) (T : Finset F) : ℕ :=
  (D + P * Fintype.card I) / T.card

def lengths (u r : I → F) (R P : ℕ) (t : F) :=
  R + 1 - P * missing u r t

theorem enough (u r : I → F) (hu : ∀ i, u i ≠ 0) (T : Finset F) (hT : T.Nonempty)
    (D P : ℕ) :
    D < ∑ t ∈ T, lengths u r (radius I D P T) P t := by
  let R := radius I D P T
  have hm : D + P * Fintype.card I < T.card * (R+1) :=
    Nat.lt_mul_div_succ _ (card_pos.mpr hT)
  have hL : T.card * (R+1) ≤ (∑ t ∈ T, lengths u r R P t) + P * (∑ t ∈ T, missing u r t) := by
    rw [mul_sum, ← sum_add_distrib]
    calc
      _ = ∑ _ ∈ T, (R+1) := by simp
      _ ≤ _ := by apply sum_le_sum; intros; unfold lengths; omega
  have hz := Nat.mul_le_mul_left P (zero_bound u r hu T)
  change D < ∑ t ∈ T, lengths u r R P t
  omega

namespace Cycle
variable {N : ℕ} [NeZero N] [DecidableEq I] [CommGroup Y] [Fintype Y]
    [DecidableEq Y] (G : Cycle N Y F) (A : Split N F)

/-- The claimed polynomial is consistent with the responses, and every
consistent polynomial of the public degree gives the requested value at 0.
We quantify over the raw coefficient vector, arbitrary client mask, all
points with a lift and an arbitrary nonempty set of labels. -/
theorem block (S : Finset (I → ZMod N)) (c : (I → ZMod N) → F)
    (E D B : ℕ) (T : Finset F) (hT : T.Nonempty)
    (hk : ∀ k ∈ S, ones (A.bad ∘ k) ≤ B)
    (hd : ∀ k ∈ S, (∑ i, (k i).val) ≤ D)
    (u r : I → F) (hu : ∀ i, u i ≠ 0)
    (v : I → Y) (hv : ∀ i, G.χ (v i) = (u i)^E)
    (x : F → I → Y) (hx : ∀ t ∈ T, ∀ i, atNode u r t i ≠ 0 →
        G.χ (x t i) = (atNode u r t i)^E) :
    let R := radius I (E*D) 2 T
    let isConsistent := fun p : F[X] => p.natDegree ≤ E*D ∧
      ∀ t ∈ T, ∀ j < lengths u r R 2 t,
        (taylor t p).coeff j =
          G.recovered A E R B j (atNode u r t) r (x t) (grid G.ev S c)
    isConsistent (along E u r S c) ∧
      ∀ p, isConsistent p → p.eval 0 = grid G.ev S c v := by
  intro R isConsistent
  have good : isConsistent (along E u r S c) := by
    refine ⟨line_degree E u r c hd, ?_⟩
    intro t ht j hj
    symm
    apply G.recovered_correct A E R B j u r t (x t) (hx t ht) c hk
    unfold lengths missing at hj
    omega
  refine ⟨good, ?_⟩
  intro p hp
  have heq : p = along E u r S c := by
    apply hermite T (lengths u r R 2) hp.1 good.1 (enough u r hu T hT _ 2)
    exact fun t ht j hj => (hp.2 t ht j hj).trans (good.2 t ht j hj).symm
  rw [heq]
  exact G.target E u r v hv S c

end Cycle
end
end DEPIR
