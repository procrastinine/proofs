module

public import Squeezing.GraphEnergyGaussianGraphs
public import Squeezing.SpectrumSystem

@[expose] public section

/-!
# Correcting the radius while preserving the linear frequency

For an observable carrying one unit of charge, replace it by its cubic
radial correction. Its error in the equation of motion still consists
of the original error and its adjoint, multiplied by bounded factors.
When the factors are local averages, changing their order costs only an
inverse volume in operator norm.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open RotationSpectrum TowerIdentity Ward
open RotationSpectrum.Radius
variable {N k : ℕ} {σ X Y : Op N} {a D C E : ℝ} {w : Magnet N}

def bias (w : Magnet N) (a : ℝ) : Op N := ((a/N:ℝ):ℂ) • w.Q
def driftError (w : Magnet N) (a : ℝ) := w.D - w.A * bias w a

theorem bias_star (w : Magnet N) (a : ℝ) : star (bias w a) = bias w a := by
  rw [bias,star_const,Complex.star_def,Complex.conj_ofReal,
    show star w.Q = w.Q from ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr w.hQ]

theorem bias_comm (w : Magnet N) (a : ℝ) : Commute (bias w a) (star w.A*w.A) :=
  HybridQuench.commute_scalar w.invariant _

theorem radial_derivative (w : Magnet N) (a : ℝ) :
    w.deriv (star w.A*w.A) =
      star w.A * driftError w a - star (driftError w a) * w.A := by
  rw [driftError,star_minus,star_mul,bias_star,Magnet.D,w.adj_deriv]
  have hc := (bias_comm w a).eq
  simp only [Magnet.deriv,neg_sub,sub_mul,mul_sub,mul_assoc] at hc ⊢
  rw [hc]
  abel

theorem corrected_error (w : Magnet N) (a : ℝ) :
    driftError w.corrected a = driftError w a +
      ((2:ℂ)⁻¹) • (driftError w a - driftError w a * (star w.A*w.A) -
        w.A * w.deriv (star w.A*w.A)) := by
  have he : w.corrected.A = w.A + ((2:ℂ)⁻¹) • (w.A-w.A*(star w.A*w.A)) := by
    change correct w.A = _
    rw [correct,Radius.factor,mul_add,mul_one,smul_right,mul_sub,mul_one]
  change w.H*w.corrected.A-w.corrected.A*w.H-w.corrected.A*bias w a = _
  rw [he]
  have hc := (bias_comm w a).eq
  simp only [driftError,Magnet.D,Magnet.deriv,mul_add,add_mul,smul_left,smul_right,
    mul_sub,sub_mul,mul_assoc] at hc ⊢
  rw [hc]
  module

theorem right_estimate (d : Density σ) (X Y : Op N) :
    prepared σ (X*Y) ≤ ‖Y‖ * prepared σ X + ‖comm X Y‖ := by
  have he : X*Y = Y*X + comm X Y := (add_sub_cancel _ _).symm
  rw [he]
  exact (prepared_add d.positive).trans (add_le_add (prepared_mul d.positive)
    (prepared_le_norm d.positive d.trace))

theorem reverse_comm (X Y : Op N) : ‖comm (star X) Y‖ = ‖comm X (star Y)‖ := by
  rw [←Magnet.star_norm (comm X (star Y))]
  change ‖star X*Y-Y*star X‖ = ‖star (X*star Y-star Y*X)‖
  rw [star_minus,star_mul,star_mul,star_star,norm_sub_rev]

theorem radial_error_bound (d : Density σ) (hm : ‖w.A‖ ≤ D)
    (hr : prepared σ (driftError w a) ≤ E) (hs : prepared σ (star (driftError w a)) ≤ E)
    (hc : ‖comm (driftError w a) (star w.A)‖ ≤ C) :
    prepared σ (w.deriv (star w.A*w.A)) ≤ 2*D*E + C := by
  rw [radial_derivative w a]
  apply (prepared_sub d.positive).trans
  apply (add_le_add (prepared_mul d.positive) (right_estimate d _ _)).trans
  rw [Magnet.star_norm,reverse_comm]
  have hd := (norm_nonneg _).trans hm
  linarith only [mul_le_mul hm hr prepared_nonneg hd,
    mul_le_mul hm hs prepared_nonneg hd,hc]

theorem correction_bound (d : Density σ)
    (ha : Average w.A 1 D N) (hb : Average (star w.A) 1 D N)
    (hx : Average (driftError w a) k C N)
    (hr : prepared σ (driftError w a) ≤ E) (hs : prepared σ (star (driftError w a)) ≤ E) :
    prepared σ (driftError w.corrected a) ≤ (2+3*D^2)*E + 10*C*D^2/N := by
  have hh := hb.mul ha
  have hm : ‖w.A‖ ≤ D := Expansion.norm ha
  have hv : ‖star w.A*w.A‖ ≤ D^2 := (norm_mul_le _ _).trans
    (by rw [Magnet.star_norm,←sq]; exact pow_le_pow_left₀ (norm_nonneg _) hm 2)
  have ht := radial_error_bound d hm hr hs (hx.small hb)
  have hu := right_estimate d (driftError w a) (star w.A*w.A)
  have he := (prepared_mul d.positive (A:=w.A) (B:=w.deriv (star w.A*w.A))).trans
    (mul_le_mul hm ht prepared_nonneg ha.positive)
  have hv' := hu.trans (add_le_add
    (mul_le_mul hv hr prepared_nonneg (sq_nonneg D)) (hx.small hh))
  rw [corrected_error]
  apply (prepared_add d.positive).trans
  rw [prepared_smul d.positive]
  have hk : ‖(2:ℂ)⁻¹‖ ≤ 1 := by norm_num
  apply (add_le_add hr (mul_le_of_le_one_left prepared_nonneg hk)).trans
  apply (add_le_add le_rfl (prepared_sub d.positive)).trans
  apply (add_le_add le_rfl (add_le_add (prepared_sub d.positive) le_rfl)).trans
  norm_num at he hv'
  simp only [div_eq_mul_inv] at he hv' ⊢
  linarith only [he,hv',hr]

end Squeezing.GraphEnergy.Gaussian
