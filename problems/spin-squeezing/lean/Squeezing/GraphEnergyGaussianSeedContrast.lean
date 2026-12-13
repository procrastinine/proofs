module

public import Squeezing.GraphEnergyGaussianSeedGraph
public import Squeezing.GraphEnergyGaussianRotorMotion

@[expose] public section

/-!
# Equilibrium correlation as the oriented spin at any time

If the normalized complex spin acts like the identity on an ensemble,
a second spin factor can be inserted on the left at small cost. The
product has charge zero. Thus the measured spin can be recovered from
a thermal correlation, with a time-independent error bound.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

open GibbsSymmetry
variable {N : ℕ} {β m : ℝ}


theorem mean_correlation (w : Magnet N) {σ : Op N} (hσ : 0 ≤ σ) (ht : basisTrace σ = 1)
    (hf : ∀ T, Commute w.Q T → mean σ T = gibbs w.H T β) (t : ℝ) (z : ℂ) :
    |mean σ (z • w.evolved t) - (z * correlation w β t).re| ≤
      prepared σ (w.A-1) * (‖z‖*‖w.A‖) := by
  have ha := Charged.one w.raises
  have hb := (ha.translate w.hH w.conserved t).smul z
  have hc := (ha.adjoint w.hQ).mul hb
  rw [neg_add_cancel] at hc
  change Charged w.Q (star w.A * (z • w.evolved t)) 0 at hc
  have he : mean σ (star w.A*(z • w.evolved t)) = (z*correlation w β t).re := by
    rw [hf _ (Charged.zero.mp hc),←base_mean w.hH,mean,mul_scalar,mul_scalar,trace_smul]
    rfl
  rw [←he,abs_sub_comm,←mean_sub,show star w.A * (z • w.evolved t) - z • w.evolved t =
      star (w.A-1) * (z • w.evolved t) by rw [Radius.star_minus,star_one,sub_mul,one_mul]]
  refine (prepared_inner hσ).trans (mul_le_mul_of_nonneg_left
    ((prepared_le_norm hσ ht).trans ?_) prepared_nonneg)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (Velocity.translate_norm w.hH) (norm_nonneg _)

theorem mean_y_plane {σ : Op N} (hσ : 0 ≤ σ) (hm : 0 < m) (H : Op N) (t : ℝ) :
    mean σ (Velocity.translate H (jy N) t)/N =
      m * mean σ ((-Complex.I) • Velocity.translate H (Spin.plane N m) t) := by
  have he : (-Complex.I) • Spin.plane N m + star ((-Complex.I) • Spin.plane N m) =
      ((2/(m*N):ℝ):ℂ) • jy N := by
    rw [Radius.star_const,Complex.star_def,map_neg,Complex.conj_I,neg_neg,
      show (-Complex.I) • Spin.plane N m + Complex.I • star (Spin.plane N m) =
        (-Complex.I) • (Spin.plane N m - star (Spin.plane N m)) by module,
      Spin.plane_imaginary,smul_smul]
    congr 1
    rw [Complex.ofReal_div,Complex.ofReal_ofNat,div_eq_mul_inv]
    linear_combination -2 * ((((m*N:ℝ):ℂ)⁻¹)) * Complex.I_sq
  have ht (X Y : Op N) : Velocity.translate H (X+Y) t =
      Velocity.translate H X t + Velocity.translate H Y t := by
    rw [Velocity.translate,mul_add,add_mul,Velocity.translate,Velocity.translate]
  have hh := congrArg (fun X => mean σ (Velocity.translate H X t)) he
  rw [ht,Velocity.translate_star,mean_add,Ward.mean_star hσ,
    Velocity.translate_smul,Velocity.translate_smul,mean_scale] at hh
  rw [div_mul_eq_mul_div,show ∀ a b : ℝ, a/(m*b) = (a/b)/m by intros;ring,
    eq_div_iff hm.ne',mul_div_assoc] at hh
  linarith only [hh]


end Squeezing.GraphEnergy.Gaussian
