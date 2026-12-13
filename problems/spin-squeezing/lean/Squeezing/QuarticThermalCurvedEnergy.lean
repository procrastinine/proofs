module

public import Squeezing.QuarticThermal
public import Squeezing.QuarticThermalCurvedBound

@[expose] public section

/-!
# Energy matching for a variable quadratic coefficient

If the spectrum of $L$ lies in $[0,1]$, the Hamiltonian lies between
the models with constant coefficients zero and one in quadratic form.
This gives the same temperature interval and planar order as before.
-/

noncomputable section
namespace Squeezing.QuarticThermal

open ChainOperators HybridCasimir HybridQuench HybridGibbs Conjecture Axial GuardHilbert
open scoped InnerProductSpace

variable {N : ℕ} {K L : Op N} {Edge : Type*} [Fintype Edge]

theorem diagonal_form {A : Op N} {ι : Type*} [Fintype ι]
    (B : OrthonormalBasis ι ℂ (Space N)) (E : ι → ℝ)
    (he : ∀ i, A (B i) = (E i : ℂ) • B i) (v : Space N) :
    expval A v = ∑ i, E i * ‖⟪B i,v⟫_ℂ‖^2 := by
  have hv := B.sum_repr v
  have hA : A v = ∑ i, ⟪B i,v⟫_ℂ • (E i:ℂ) • B i := by
    conv_lhs => rw [←hv]
    simp only [map_sum,map_smul,he,B.repr_apply_apply]
  rw [expval,hA,inner_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_smul_right,inner_smul_right,←mul_assoc,mul_comm _ (E i:ℂ),mul_assoc,
    Complex.re_ofReal_mul]
  congr 1
  have hcon : (starRingEnd ℂ) (inner ℂ (B i) v) = inner ℂ v (B i) := inner_conj_symm _ _
  rw [←hcon,mul_comm,←Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.sq_norm]

namespace Levels

variable (s : Levels K L)

theorem sandwich (hb : ∀ i, s.b i ∈ Set.Icc (0:ℝ) 1) (v : Space N) :
    expval (K + profile N (potential N 0)) v ≤ expval (curved K L) v ∧
    expval (curved K L) v ≤ expval (K + profile N (potential N 1)) v := by
  have ht (a : ℝ) : expval (K + profile N (potential N a)) v =
      ∑ i, (s.E i + potential N a (s.m i)) * ‖⟪s.B i,v⟫_ℂ‖^2 :=
    diagonal_form _ _ (profile_eigenbasis s.B s.E s.m s.hE s.hm _) _
  have hmono (u w : ℝ) (h : u ≤ w) (i : Fin (2^N)) :
      s.E i + potential N u (s.m i) ≤ s.E i + potential N w (s.m i) :=
    add_le_add_right (add_le_add_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right h (sq_nonneg _)) (by positivity)) _) _
  rw [ht,ht,diagonal_form _ _ s.he]
  exact ⟨Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (hmono _ _ (hb i).1 i) (sq_nonneg _),
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (hmono _ _ (hb i).2 i) (sq_nonneg _)⟩

end Levels

theorem curved_bounds (hN : 0 < N) (l r : Edge → Fin N) (J : Edge → ℝ)
    {D : ℝ} (habs : (∑ e, |J e|) ≤ D*N) (hneg : Polarized.negativeMass J ≤ N/32)
    (hL : Rotational L) (s : Levels (base l r J) L) (hb : ∀ i, s.b i ∈ Set.Icc (0:ℝ) 1) :
    Bounds (curved (base l r J) L) D := by
  refine ⟨curved_symmetric (base_rotational _ _ _) hL,
    curved_conserved (base_rotational _ _ _) hL,?_,s.plane_bound (fun i => (hb i).1)⟩
  intro v hv
  have h := s.sandwich hb v
  have h₀ := (bounds hN l r J habs hneg (le_refl 0) zero_le_one).width v hv
  have h₁ := (bounds hN l r J habs hneg zero_le_one (le_refl 1)).width v hv
  exact ⟨h₀.1.trans h.1,h.2.trans h₁.2⟩

theorem curved_trial (hN : 0 < N) (l r : Edge → Fin N) (J : Edge → ℝ)
    (hcut : Polarized.favorable l r J) (s : Levels (base l r J) L)
    (hb : ∀ i, s.b i ∈ Set.Icc (0:ℝ) 1) :
    ∃ v : Space N, ‖v‖ = 1 ∧
      expval (curved (base l r J) L) v ≤ -(N:ℝ)/4-3/16-N/64 := by
  obtain ⟨v,hv,ht⟩ := cut_trial hN l r J hcut 1
  exact ⟨v,hv,(s.sandwich hb v).2.trans (ht.trans
    (sub_le_sub_right (energy hN _ _ _ (le_refl 1)) _))⟩

theorem parallel_lower (hN : 0 < N) (l r : Edge → Fin N) (J : Edge → ℝ) :
    -(N:ℝ)/4 - 1/2 ≤ expval (magnet l r J 0) (plusX N) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have he : expval (HybridQuench.exchange l r J) (plusX N) = 0 := by
    rw [expval,exchange_kills_symmetric _ _ _ _ (plusX_symmetric _),inner_zero_right,Complex.zero_re]
  have hc : expval (casimir N) (plusX N) / (N:ℝ) ≤ ((N:ℝ)+2)/4 := by
    rw [div_le_iff₀ hn]
    linarith only [HybridCap.casimir_upper _ (plusX_norm N)]
  have hp := (potential_bounds hN (le_refl 0) zero_le_one _ (plusX_norm N)).1
  rw [magnet,form_add,base,form_add,he,CollectiveTraces.expval_rsmul,
    div_mul_eq_mul_div,neg_one_mul]
  simp only [neg_div]
  linarith only [hc,hp]

theorem log_two_bound : Real.log 2 ≤ 7/8 := by
  have hs := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.sqrt 2)
  rw [Real.log_sqrt (by norm_num)] at hs
  nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]

theorem curved_match (hN : 256 ≤ N) (l r : Edge → Fin N) (J : Edge → ℝ)
    {D : ℝ} (hD : 0 ≤ D) (habs : (∑ e, |J e|) ≤ D*N)
    (hneg : Polarized.negativeMass J ≤ N/32) (hcut : Polarized.favorable l r J)
    (hL : Rotational L) (s : Levels (base l r J) L) (hb : ∀ i, s.b i ∈ Set.Icc (0:ℝ) 1) :
    let H := curved (base l r J) L
    ∃ β ∈ Set.Icc (Polarized.hot D) 64, gibbs H H β = expval H (plusX N) ∧
      (N:ℝ)^2/8 ≤ gibbs H (planar N) β := by
  have hn : 0 < N := by omega
  have hw := curved_bounds hn l r J habs hneg hL s hb
  have hp := s.sandwich hb (plusX N)
  apply hw.crossing hN hD (hp.2.trans (energy hn _ _ _ (le_refl 1)))
  obtain ⟨v,hv,hc⟩ := curved_trial hn l r J hcut s hb
  apply (energy_entropy _ hw.symm 64 (by norm_num) v hv).trans
  apply le_trans _ ((parallel_lower hn l r J).trans hp.1)
  have hs : (256:ℝ) ≤ N := by exact_mod_cast hN
  linarith only [hc,hs,mul_le_mul_of_nonneg_left log_two_bound (Nat.cast_nonneg N)]

end Squeezing.QuarticThermal
