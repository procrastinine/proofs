module

public import Squeezing.GraphEnergyThermalFloorWindow
public import Squeezing.MixedNoiseUncertainty

@[expose] public section

/-!
# The two ranges of transverse readout angles

A readout close to the charge inherits a definite contribution from
the short-spin band. Away from that direction the commutator with
charge gives an uncertainty bound proportional to the mean spin.
-/

noncomputable section
namespace Squeezing.GraphEnergy.ThermalFloor
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT Ward GraphDynamics GibbsSymmetry
open scoped InnerProductSpace
open Finset
open Gaussian (step step_pos step_sq step_normal)
open Radial (shortProj band cutoff)
open GraphSpin (P_commute P_idem P_hermitian P_mul casimir_P)

variable {N : ℕ} {σ A B : Op N} {K c q u v : ℝ}


theorem transverse_sq (d : Density σ) (u v : ℝ) :
    prepared σ (transverse N u v)^2 = mean σ ((transverse N u v)^2) := by
  have hh : star (transverse N u v) = transverse N u v :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (transverse_symmetric _ _)
  rw [prepared_sq d.positive,hh,sq]

theorem transverse_pos (d : Density σ) (u v : ℝ) :
    0 ≤ mean σ ((transverse N u v)^2) :=
  (transverse_sq d u v) ▸ sq_nonneg _

theorem charge_triangle (d : Density σ) (u v : ℝ) :
    |v| * prepared σ (window N*jz N) ≤ prepared σ (transverse N u v) +
      |u| * prepared σ (window N*jy N) := by
  have hh := prepared_sub (A:=window N * transverse N u v)
    (B:=(u:ℂ) • (window N * jy N)) d.positive
  have he : window N * transverse N u v - (u:ℂ) • (window N * jy N) =
      (v:ℂ) • (window N * jz N) := by
    rw [jy,transverse_split N u v,mul_add,mul_scalar,mul_scalar,add_sub_cancel_left]
  rw [he,prepared_smul d.positive,prepared_smul d.positive,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs] at hh
  exact hh.trans (add_le_add ((prepared_mul d.positive).trans
    (mul_le_of_le_one_left prepared_nonneg (window_norm N))) le_rfl)

theorem small_angle (d : Density σ) (hn : 0 < N) (hu : |u| ≤ 1/256) (hv : u^2+v^2=1) :
    prepared σ (window N*jz N)^2 ≤ 32*mean σ ((transverse N u v)^2) + 8 := by
  have hh : 1/2 ≤ |v| := by
    nlinarith only [abs_nonneg v,sq_abs v,sq_abs u,hv,
      pow_le_pow_left₀ (abs_nonneg u) hu 2]
  have h₁ := (mul_le_mul_of_nonneg_right hh prepared_nonneg).trans (charge_triangle d u v)
  have h₂ := mul_le_mul hu (transverse_window d hn) prepared_nonneg (by norm_num)
  have h₃ : prepared σ (window N*jz N) ≤ 4*prepared σ (transverse N u v) + 2 := by
    linarith only [h₁,h₂]
  rw [←transverse_sq d]
  linarith only [pow_le_pow_left₀ prepared_nonneg h₃ 2,
    sq_nonneg (4*prepared σ (transverse N u v)-2)]

theorem uncertainty (d : Density σ) (hn : 0 < N) (hK : 0 < K)
    (hq : mean σ ((jz N)^2)/(N:ℝ) ≤ K) (u v : ℝ) :
    u^2 * mean σ (jx N)^2 ≤ 4*K*N*mean σ ((transverse N u v)^2) := by
  have hc : transverse N u v*jz N-jz N*transverse N u v =
      Complex.I • ((u:ℂ) • jx N) := by
    rw [smul_smul,mul_comm]
    exact (SpinLimit.transverse_brackets N u v).1
  let p := u*mean σ (jx N) / (2*K*N)
  have hh := shifted_positive d.positive (transverse_symmetric _ _)
    (Axial.spin_ladder N).symmetric hc p
  rw [mean_scale] at hh
  have hq' := (div_le_iff₀ (by positivity : (0:ℝ) < N)).mp hq
  have he : 0 ≤ mean σ ((transverse N u v)^2) + p^2*(K*N) - p*(u*mean σ (jx N)) := by
    linarith only [hh,mul_le_mul_of_nonneg_left hq' (sq_nonneg p)]
  unfold p at he
  field_simp at he
  linarith only [he]

theorem large_angle (d : Density σ) (hn : 0 < N) (hK : 0 < K)
    (hq : mean σ ((jz N)^2)/(N:ℝ) ≤ K) (hu : 1/256 ≤ |u|) (v : ℝ) :
    (1/(262144*K)) * mean σ (jx N)^2 ≤ N*mean σ ((transverse N u v)^2) := by
  have hh := pow_le_pow_left₀ (by norm_num) hu 2
  rw [sq_abs] at hh
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [uncertainty d hn hK hq u v,mul_le_mul_of_nonneg_right hh
    (sq_nonneg (mean σ (jx N)))]

end Squeezing.GraphEnergy.ThermalFloor
