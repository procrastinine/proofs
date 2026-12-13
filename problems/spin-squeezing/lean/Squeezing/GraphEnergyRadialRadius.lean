module

public import Squeezing.GraphEnergyRadialStein
public import Squeezing.GraphEnergyGaussianConcentration

@[expose] public section

/-!
# Energy and the diagonal of the squared total spin
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open Conjecture Exchange CollectiveTraces QuarticThermal QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι]

open Gaussian (step step_pos step_normal step_le)
open MeanField Sharp
variable {P : Mat N} {u v c m L : ℝ}
  {b : OrthonormalBasis ι ℂ (Space N)} {g q : ι → ℝ} {f d : ℝ → ℝ → ℝ}

open HybridGibbs Mixed MixedNoise Velocity.Pointer
open Gaussian (radial radial_symm radialCost)
open Layer.Thermal (pressure Ordered)

def radiusMean (w : Space N) := (N:ℝ)⁻¹ * expval (casimir N) w

theorem radius_split (w : Space N) :
    radiusMean w = expval (inPlane (uniform N)) w + expval (component Z (uniform N)) w := by
  rw [radiusMean,←expval_rsmul,←V_uniform,V,form_add]
  rfl

theorem energy_split (P : Mat N) (u v : ℝ) (w : Space N) :
    expval (coupling P u v) w - u*radiusMean w =
      u * expval (inPlane (P-uniform N)) w + v * expval (component Z (P-uniform N)) w -
        (u-v) * expval (component Z (uniform N)) w := by
  have hx : inPlane P = inPlane (P-uniform N) + inPlane (uniform N) := by
    rw [←inPlane_add,sub_add_cancel]
  have hz : component Z P = component Z (P-uniform N) + component Z (uniform N) := by
    rw [←component_add,sub_add_cancel]
  rw [generator_eval,radius_split,hx,hz,form_add,form_add]
  ring

theorem radius_loss (h : Regular P 0) (hn : 0 < N) (hu : 0 < u) (hv : 0 ≤ v)
    (hj : v ≤ u) (w : Space N) :
    |expval (coupling P u v) w / u - radiusMean w| ≤ energyLoss P w := by
  rw [show expval (coupling P u v) w / u - radiusMean w =
    (expval (coupling P u v) w - u*radiusMean w)/u by field_simp]
  rw [energy_split,abs_div,abs_of_pos hu,div_le_iff₀ hu,energyLoss]
  refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos hu,abs_of_nonneg hv,abs_of_nonneg (sub_nonneg.mpr hj),
    abs_of_nonneg (component_nonneg z_axis (uniform_psd hn) w)]
  linarith only [mul_nonneg hu.le (fields_nonneg h w),
    mul_nonneg hv (component_nonneg z_axis (uniform_psd hn) w),
    mul_le_mul_of_nonneg_right hj (abs_nonneg (expval (component Z (P-uniform N)) w))]

theorem score_size (h : Regular P 0) (hu : 0 < u) (hv : 0 ≤ v) (hj : v ≤ u)
    (hm : Phase u m) {w : Space N} (hw : ‖w‖=1) :
    |expval (coupling P u v) w / u - N*m^2| ≤ N := by
  refine (abs_sub _ _).trans ?_
  rw [abs_div,abs_of_pos hu,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)*m^2)]
  have hh := (norm_bound (coupling P u v) w hw).trans (coupling_bound h le_rfl u v)
  rw [localNorm,abs_of_pos hu,abs_of_nonneg hv] at hh
  have hx := pow_le_pow_left₀ hm.bounds.1 hm.bounds.2.le 2
  rw [←le_sub_iff_add_le,div_le_iff₀ hu]
  linarith only [hh,mul_le_mul_of_nonneg_left hx (show 0 ≤ N*u by positivity),
    mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg (α:=ℝ) N)]

theorem radial_eval (hn : 0 < N) {w : Space N} (hw : ‖w‖=1) (m : ℝ) :
    expval (radial N m) w = step N * (radiusMean w - N*m^2) := by
  rw [radial,spinError,expval_rsmul,eval_sub,expval_rsmul,eval_one,hw,radiusMean]
  field_simp

theorem point_eq (hn : 0 < N) (u m e : ℝ) :
    yCoord N u m e = step N * (e/u - N*m^2) := by
  have hs := step_pos hn
  rw [yCoord,div_eq_iff hs.ne']
  simp only [div_eq_mul_inv,mul_inv_rev]
  have h₁ : step N ^ 2 = (N:ℝ)⁻¹ := Gaussian.step_sq N
  rw [←h₁]
  linear_combination m^2 * (step_normal hn)

theorem radial_jensen {w : Space N} (hw : ‖w‖=1) (m : ℝ) :
    expval (radial N m) w ^ 2 ≤ expval ((radial N m)^2) w := by
  have ht := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (radial_symm N m)
  rw [sq (radial N m),square_form ht,←sq_abs]
  have he : |expval (radial N m) w| ≤ ‖radial N m w‖ := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [hw,one_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) he _


end Squeezing.GraphEnergy.Radial
