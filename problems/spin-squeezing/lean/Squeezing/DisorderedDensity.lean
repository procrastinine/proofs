module

public import Squeezing.DisorderedFluctuations

@[expose] public section

/-!
# Energy-density matching at fixed inverse temperature

The exchange energy has fluctuations of order at most the square root
of the volume at the stationary temperature. Since the axial tilt costs
at most a factor of two in the partition sum, the energy density of
the tilted equilibrium converges to that of the polarized input.
-/

noncomputable section
namespace Squeezing.Disordered

open ChainOperators HybridCasimir HybridGibbs Conjecture GuardHilbert QuarticThermal Axial

variable {N n : ℕ} {K : Op N} {β C : ℝ} {ι : Type*} {E m : ι → ℝ}

theorem single_energy (hN : 0 < N) (hβ : 0 ≤ β) (i : ι)
    (hm : |m i| ≤ (N:ℝ)/2) :
    |weights (fun j => E j + potential N 1 (m j)) β i * (E i + potential N 1 (m i))| ≤
      (weights E β i * E i^2 + (N:ℝ)*weights E β i)/(2*Real.sqrt N) +
      5/4 * (weights E β i * m i^2)/N := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hf : 0 ≤ potential N 1 (m i) := by unfold potential; positivity
  have hw : weights (fun j => E j + potential N 1 (m j)) β i ≤ weights E β i :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (le_add_of_nonneg_right hf) (neg_nonpos.mpr hβ))
  have hp : 0 < weights E β i := Real.exp_pos _
  rw [abs_mul,abs_of_pos (show 0 < weights _ β i from Real.exp_pos _)]
  apply (mul_le_mul hw (abs_add_le _ _) (abs_nonneg _) hp.le).trans
  rw [mul_add,abs_of_nonneg hf]
  apply add_le_add
  · rw [le_div_iff₀ (by positivity : 0 < (2:ℝ)*Real.sqrt N)]
    have hs := sq_nonneg (|E i| - Real.sqrt N)
    rw [sub_sq,sq_abs,Real.sq_sqrt hn.le] at hs
    linarith only [mul_nonneg hp.le hs]
  · exact (mul_le_mul_of_nonneg_left (potential_le hN hm) hp.le).trans_eq (by ring)

theorem fluctuation_transfer (hN : 0 < N) (hC : 0 ≤ C)
    {u v w z : ℝ} (hz : 0 < z) (hw : z/2 ≤ w)
    (hv : v ≤ (N:ℝ)/3*z) (hu : u ≤ (N:ℝ)*C*z) :
    (u + (N:ℝ)*z)/(2*Real.sqrt N) + 5/4*v/N ≤ (C+2)*Real.sqrt N*w := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hp : 0 < (N:ℝ) := by positivity
  have hr : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr hn
  have hh : ((N:ℝ)*C*z + (N:ℝ)*z)/(2*Real.sqrt N) = (C+1)*Real.sqrt N*(z/2) := by
    rw [div_eq_iff (by positivity : (2:ℝ)*Real.sqrt N ≠ 0)]
    linear_combination -(C+1)*z * Real.sq_sqrt hp.le
  apply (add_le_add (div_le_div_of_nonneg_right (add_le_add_left hu _) (by positivity))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv
      (by norm_num : (0:ℝ) ≤ 5/4)) hp.le)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hw (by positivity))
  rw [hh,show 5/4*((N:ℝ)/3*z)/N = 5/12*z by field_simp; ring]
  linarith only [mul_le_mul_of_nonneg_right hr hz.le,hz]

theorem tilted_energy (hN : 0 < N) (hβ : β ∈ Set.Icc (0:ℝ) 1) (hC : 0 ≤ C)
    [Fintype ι] [Nonempty ι] (B : OrthonormalBasis ι ℂ (Space N))
    (he : ∀ i, K (B i) = (E i:ℂ) • B i) (hm : ∀ i, jz N (B i) = (m i:ℂ) • B i)
    (hq : (∑ i, weights E β i * m i^2) ≤ (N:ℝ)/3 * (∑ i,weights E β i))
    (hc : (∑ i, weights E β i * E i^2) ≤ (N:ℝ)*C * (∑ i,weights E β i)) :
    |gibbs (tilted K) (tilted K) β| ≤ (C+2)*Real.sqrt N := by
  let F i := E i + potential N 1 (m i)
  have hf : ∀ i, tilted K (B i) = (F i:ℂ) • B i :=
    profile_eigenbasis B E m he hm _
  have ha (i) := charge_cap (B.norm_eq_one i) (hm i)
  have hw := tilt_partition hN hβ.2 ha hq
  rw [gibbs_diagonal _ _ _ B F hf]
  simp_rw [level_expval _ _ _ (B.norm_eq_one _) (hf _)]
  change |(∑ i,weights F β i * F i)/(∑ i,weights F β i)| ≤ _
  rw [abs_div,abs_of_pos (weights_pos F β),div_le_iff₀ (weights_pos F β)]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun i _ => single_energy (E:=E) hN hβ.1 i (ha i))).trans
  rw [Finset.sum_add_distrib,←Finset.sum_div,←Finset.sum_div,←Finset.mul_sum,
    Finset.sum_add_distrib,←Finset.mul_sum]
  exact fluctuation_transfer hN hC (weights_pos _ _) hw hq hc

theorem matching_error (hn : 0 < n) (hβ : β ∈ Set.Icc (0:ℝ) 1)
    (hs : deriv cellZ β = 0) :
    |expval (hamiltonian n) (plusX (4*n)) - gibbs (hamiltonian n) (hamiltonian n) β| ≤
      (curvature β+3)*Real.sqrt (4*n:ℕ) := by
  have hN : 0 < 4*n := by omega
  have hc := curvature_nonnegative β
  have hu : |gibbs (hamiltonian n) (hamiltonian n) β| ≤
      (curvature β+2)*Real.sqrt (4*n:ℕ) := by
    obtain ⟨B,E,m,he,hm,ha⟩ := statistics n
    let : NeZero (2^(4*n)) := ⟨by positivity⟩
    obtain ⟨hz,_,hq⟩ := ha β
    apply tilted_energy hN hβ hc B he hm
    · rw [hz]
      exact hq
    · rw [hz,energy_variance (fun t => (ha t).1) hs hn]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show n ≤ 4*n by omega)) hc) (pow_nonneg (cellZ_pos β).le _)
  have hp := polarized_tilt hN
  have he : expval (background n) (plusX (4*n)) = 0 := by
    simp [expval,background_plus]
  apply (abs_sub _ _).trans
  rw [hamiltonian,tilted,form_add,he,zero_add,abs_of_nonneg hp.1]
  have hr : 1 ≤ Real.sqrt (4*n:ℕ) := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
  unfold hamiltonian tilted at hu
  linarith only [hu,hr,hp.2]

end Squeezing.Disordered
