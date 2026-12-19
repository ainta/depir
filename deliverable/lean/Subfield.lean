import CurveMoments

/-! The nonzero subfield points and the line filter. The sums run
over powers of a primitive root, so no separate embedding is needed. -/

open Finset
namespace DEPIR.Binary
noncomputable section
variable {F : Type*} [Field F] {w τ : F} {N Q t : ℕ}

lemma smaller_root (hτ : IsPrimitiveRoot τ (Q^t-1)) (hQ : 2<Q) (ht : 0<t) :
    ∃ w : F, IsPrimitiveRoot w (Q-1) := by
  have hp : 0<Q^t-1 := by have := Nat.le_pow (a:=Q) ht; omega
  have hd := Nat.sub_one_dvd_pow_sub_one Q t
  have he := Nat.div_pos (Nat.le_of_dvd hp hd) (by omega : 0<Q-1)
  have hu := hτ.pow_of_dvd (Nat.ne_of_gt he) (Nat.div_dvd_of_dvd hd)
  rw [Nat.div_eq_of_eq_mul_right he (Nat.div_mul_cancel hd).symm] at hu
  exact ⟨_,hu⟩

lemma filter_line (hw : IsPrimitiveRoot w N) (hn : 0<N) (hc : (N:F)=1)
    (a j : ℕ) [Decidable (j ≡ a [MOD N])] :
    (∑ i ∈ range N, ((w^a)⁻¹*w^j)^i) = if j ≡ a [MOD N] then 1 else 0 := by
  have he : w ≠ 0 := hw.ne_zero hn.ne'
  have ha := pow_ne_zero a he
  split
  · next h =>
    have hx : w^j = w^a := pow_eq_pow_of_modEq h hw.pow_eq_one
    simp [hx,inv_mul_cancel₀ ha,hc]
  · next h =>
    have hx : w^j ≠ w^a := by
      intro hh
      apply h
      have hj : w^(j%N) = w^j := by rw [hw.eq_orderOf]; exact pow_mod_orderOf _ _
      have hb : w^(a%N) = w^a := by rw [hw.eq_orderOf]; exact pow_mod_orderOf _ _
      exact hw.pow_inj (Nat.mod_lt j hn) (Nat.mod_lt a hn) (hj.trans (hh.trans hb.symm))
    have hz : (w^a)⁻¹*w^j - 1 ≠ 0 :=
      sub_ne_zero.mpr (fun heq => hx ((inv_mul_eq_one₀ ha).mp heq).symm)
    have hn' : ((w^a)⁻¹*w^j)^N=1 := by
      rw [mul_pow,inv_pow,← pow_mul,← pow_mul,mul_comm a N,mul_comm j N,
          pow_mul,pow_mul,hw.pow_eq_one]
      simp
    have hv := geom_sum_mul ((w^a)⁻¹*w^j) N
    rw [hn',sub_self] at hv
    exact (mul_eq_zero.mp hv).resolve_right hz

lemma line_sum (hw : IsPrimitiveRoot w N) (hn : 0<N) (hc : (N:F)=1) (a j : ℕ)
    [Decidable (j ≡ a [MOD N])] (p z : F) :
    (∑ i ∈ range N, (p*((w^a)⁻¹)^i)*(z*w^i)^j) =
      p*z^j*(if j ≡ a [MOD N] then 1 else 0) := by
  rw [← filter_line hw hn hc a j,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_pow,mul_pow,← pow_mul w i j,mul_comm i j,pow_mul w j i]
  ring

variable [DecidableEq F]
def nodes (w : F) (N : ℕ) := (range N).image fun i => w^i

lemma num_nodes (hw : IsPrimitiveRoot w N) : (nodes w N).card = N := by
  rw [nodes, card_image_of_injOn,card_range]
  intro i hi j hj
  exact hw.pow_inj (mem_range.mp hi) (mem_range.mp hj)

lemma fixed_nodes (hw : IsPrimitiveRoot w (Q-1)) (hQ : 2<Q) :
    ∀ c ∈ nodes w (Q-1), c^Q = c := by
  intro c h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  rw [← pow_mul,mul_comm,pow_mul]
  have he : w^Q=w := by
    calc
      _ = w^(Q-1+1) := by rw [Nat.sub_add_cancel (by omega : 1≤Q)]
      _ = _ := by rw [pow_succ,hw.pow_eq_one,one_mul]
  rw [he]

omit [DecidableEq F] in
lemma cast_count [CharP F 2] {b : ℕ} (hQ : 2<2^b) : ((2^b-1 : ℕ):F) = 1 := by
  have hb : b ≠ 0 := by intro h; simp [h] at hQ
  have htwo : (2:F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 2
  rw [Nat.cast_sub (by omega : 1≤2^b),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
    htwo,zero_pow hb,zero_sub]
  exact neg_eq_of_add_eq_zero_right (by rw [one_add_one_eq_two,htwo])

end
end DEPIR.Binary

