module

public import Squeezing.GraphEnergyGaussianBalanceSectors

@[expose] public section

/-!
# Comparing raising and lowering amplitudes

When a squared amplitude is at least one half, a commutator bound
controls the difference of amplitudes linearly. On the remaining
eigenvectors the radial defect is at least one half in magnitude.
Splitting this way retains the small commutator factor even there.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian.Balance
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

open GibbsSymmetry RotationSpectrum.Radius

variable {N : ℕ} {w : Magnet N} {β a D : ℝ}


open RotationSpectrum.Magnet

theorem scalar_skew {x y h : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : |x^2-y^2| ≤ h) :
    (x-y)^2 ≤ 2*h^2 + 4*h*(x^2-1)^2 := by
  have hh := (abs_nonneg _).trans he
  rcases le_total (1/2) (x^2) with hg|hg
  · have h₁ : 1/2 ≤ (x+y)^2 := hg.trans (pow_le_pow_left₀ hx (le_add_of_nonneg_right hy) 2)
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs,sq_sub_sq, mul_pow] at h₂
    apply le_add_of_le_of_nonneg _ (by positivity)
    linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (sq_nonneg (x-y))]
  have h₁ : (x-y)^2 ≤ h := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg hx hy)] at he
    have h₂ : |x-y| ≤ x+y := abs_le.mpr ⟨by linarith,by linarith⟩
    rw [←sq_abs,sq]
    exact (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)).trans he
  have h₂ : 1 ≤ 4*(x^2-1)^2 := by nlinarith only [hg,sq_nonneg (x^2-1/2)]
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hh,sq_nonneg h]

theorem vector_skew (w : Magnet N) {v : Space N} (hv : ‖v‖ = 1)
    (hd : ‖star w.A*w.A-w.A*star w.A‖ ≤ D) :
    (‖w.A v‖ - ‖star w.A v‖)^2 ≤
      2*D^2 + 4*D*expval (star (star w.A*w.A-1)*(star w.A*w.A-1)) v := by
  have hD := (norm_nonneg _).trans hd
  have he := (abs_expval_le _ v hv).trans hd
  have hh := expval_sq (star w.A) v
  rw [star_star] at hh
  rw [Magnet.expval_sub,expval_sq,hh] at he
  apply (scalar_skew (norm_nonneg _) (norm_nonneg _) he).trans
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [expval_sq]
  have hi : expval (1:Op N) v = 1 := by simpa [hv] using expval_sq (1:Op N) v
  have hu : |expval (star w.A*w.A-1) v| ≤ ‖(star w.A*w.A-1) v‖ :=
    (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq (by rw [hv,one_mul]))
  rw [Magnet.expval_sub,expval_sq,hi] at hu
  exact sq_le_sq.mpr (hu.trans_eq (abs_of_nonneg (norm_nonneg _)).symm)


end Squeezing.GraphEnergy.Gaussian.Balance
