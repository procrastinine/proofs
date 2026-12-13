module

public import Squeezing.SharpPressureCorrelation

@[expose] public section

/-!
# An entropy bound for the small spectral modes of an interaction

A quadratic form with small operator norm is controlled by the entropy
deficit of the actual density and the sum of squared couplings. The
measured Pauli axis may be chosen separately at each site.
-/

noncomputable section
namespace Squeezing.SharpPressure

open ChainOperators GuardHilbert GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField
open HybridCasimir HybridGibbs Mixed MixedNoise SpinTraces OAT ThermalQuench Exchange
open ProductEnergy (massCoin)
open GibbsSymmetry NormedSpace Filter
open Finset hiding diag
open scoped Topology InnerProductSpace

variable {N : ℕ} {σ : Op N} {A : Fin N → Single} {z D : ℝ} {T : Mat N}

theorem axes_tilt (d : Density σ) (ha : ∀ i, Axis (A i)) (hz : z ∈ Set.Ico (0:ℝ) 1)
    (hs : T.IsSymm) (hl : ((1/16:ℝ) • (1:Mat N) + T).PosSemidef)
    (hu : ((1/16:ℝ) • (1:Mat N) - T).PosSemidef) :
    d.entropy + mean σ (fields σ z) +
      (mean σ (axes A T) - (2*z-z^2)/4 * quad T (measured σ A)) ≤
      pressure σ z + (diag T + 16*frob T) := by
  obtain ⟨c,he⟩ := axes_basis ha
  rw [←measured_mean d z T he]
  apply golden d (fields_symmetric σ z) c
  simp_rw [fields_probability d ha hz (c.norm_eq_one _) (he _),mul_assoc]
  rw [←Finset.mul_sum,Real.exp_add]
  exact mul_le_mul_of_nonneg_left ((readout_law d ha hz).quadratic hs hl hu) (Real.exp_pos _).le

def shortfall (d : Density σ) (a : ℝ) :=
  (∑ i, sitePressure a (radius σ i)) - a*intensity σ - d.entropy

theorem axes_unit (d : Density σ) (ha : ∀ i, Axis (A i)) (hs : T.IsSymm)
    (hl : ((1/16:ℝ) • (1:Mat N) + T).PosSemidef)
    (hu : ((1/16:ℝ) • (1:Mat N) - T).PosSemidef) (a : ℝ) :
    mean σ (axes A T) ≤ quad T (measured σ A)/4 + shortfall d a + diag T + 16*frob T := by
  let F := fun z : ℝ => (2*z-z^2)/4 * quad T (measured σ A) +
    shortfall d a + diag T + 16*frob T + N*((1-z)*|a|)
  have hc : Continuous F := by unfold F; fun_prop
  have ht := hc.continuousWithinAt (s:=Set.Iio 1) (x:=1) |>.tendsto
  have hi : mean σ (axes A T) ≤ F 1 := by
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (by norm_num : (0:ℝ) < 1))] with z hz h₀
    have hw : z ∈ Set.Ico (0:ℝ) 1 := ⟨(show 0 < z from h₀).le,hz⟩
    unfold F shortfall
    linarith only [axes_tilt d ha hw hs hl hu,pressure_loss d hw a]
  unfold F at hi
  linarith only [hi]

theorem axes_scale (A : Fin N → Single) (T : Mat N) (D : ℝ) :
    axes A (D • T) = (D:ℂ) • axes A T := by
  simp only [axes,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_mul,
    Finset.smul_sum,smul_smul]

/-- With D simultaneous quadratic forms, each can spend a fraction 1/D
of the entropy deficit. -/
theorem component_general (d : Density σ) (ha : ∀ i, Axis (A i)) (hD : 0 < D)
    (T : Mat N) (hs : T.IsSymm)
    (hl : ((1/(16*D):ℝ) • (1:Mat N) + T).PosSemidef)
    (hu : ((1/(16*D):ℝ) • (1:Mat N) - T).PosSemidef) (a : ℝ) :
    mean σ (axes A T) ≤ quad T (measured σ A)/4 + shortfall d a/D + diag T + 16*D*frob T := by
  have hl' := hl.smul hD.le
  have hu' := hu.smul hD.le
  have he : D*(1/(16*D)) = 1/16 := by field_simp
  rw [smul_add,smul_smul,he] at hl'
  rw [smul_sub,smul_smul,he] at hu'
  have hh := axes_unit d ha (hs.smul D) hl' hu' a
  rw [axes_scale,mean_scale,quad_scale,diag_scale _ hD.le,frob_scale] at hh
  apply le_of_mul_le_mul_left _ hD
  refine hh.trans_eq ?_
  field_simp

theorem component_bound {B : Single} (d : Density σ) (ha : Axis B)
    (T : Mat N) (hs : T.IsSymm)
    (hl : ((1/48:ℝ) • (1:Mat N) + T).PosSemidef)
    (hu : ((1/48:ℝ) • (1:Mat N) - T).PosSemidef) (a : ℝ) :
    mean σ (component B T) ≤ quad T (mag σ B)/4 +
      ((∑ i, sitePressure a (radius σ i)) - a*intensity σ - d.entropy)/3 +
      diag T + 48*frob T := by
  have hh := component_general d (A:=fun _ => B) (fun _ => ha)
    (by norm_num : (0:ℝ)<3) T hs (by norm_num; exact hl) (by norm_num; exact hu) a
  rw [show (16:ℝ)*3=48 by norm_num] at hh
  exact hh

end Squeezing.SharpPressure
