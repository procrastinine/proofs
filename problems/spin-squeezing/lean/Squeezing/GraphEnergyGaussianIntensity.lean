module

public import Squeezing.GraphEnergyGaussianMoments
public import Squeezing.GraphEnergyMeanRadius

@[expose] public section

/-!
# Charge-dependent raising intensities

A single smooth measurement of the squared spin controls the intensity
of both charged transitions out of each energy eigenspace, including
the weights needed for an axial susceptibility.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open GraphDynamics Layer.Thermal RotationSpectrum
variable {N : ℕ} {P : Mat N} {J Jz β m c z D : ℝ} {w : Magnet N}

def row (b : w.Frame) (i : b.ι) := ∑ j, b.strength i j
def col (b : w.Frame) (i : b.ι) := ∑ j, b.strength j i

theorem row_nonneg (b : w.Frame) (i : b.ι) : 0 ≤ row b i :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem col_nonneg (b : w.Frame) (i : b.ι) : 0 ≤ col b i :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem row_one (b : (system J Jz P).Frame) (hn : 0 < N) (i : b.ι) : row b i ≤ 1 := by
  have hh : ‖(system J Jz P).A‖ ≤ 1 := by
    change ‖Spin.plane N 1‖ ≤ 1
    simpa only [inv_one] using Spin.norm_plane hn zero_lt_one
  rw [row,show (∑ j, b.strength i j) = _ from b.square _ i,Magnet.expval_sq]
  apply pow_le_one₀ (norm_nonneg _)
  apply ((system J Jz P).A.le_opNorm _).trans
  rwa [b.B.norm_eq_one,mul_one]

theorem col_one (b : (system J Jz P).Frame) (hn : 0 < N) (i : b.ι) : col b i ≤ 1 := by
  have hh : ‖(system J Jz P).A‖ ≤ 1 := by
    change ‖Spin.plane N 1‖ ≤ 1
    simpa only [inv_one] using Spin.norm_plane hn zero_lt_one
  rw [col,show (∑ j, b.strength j i) = _ from b.reverse_square _ i]
  have he := Magnet.expval_sq (star (system J Jz P).A) (b.B i)
  rw [star_star] at he
  rw [he]
  apply pow_le_one₀ (norm_nonneg _)
  apply ((star (system J Jz P).A).le_opNorm _).trans
  rwa [b.B.norm_eq_one,mul_one,Magnet.star_norm]

theorem eval_scalar (a : ℝ) (T : Op N) (v : Space N) :
    expval ((a:ℂ) • T) v = a*expval T v := re_smul _ _ _

theorem plane_product (N : ℕ) : star (Spin.plane N 1)*Spin.plane N 1 =
    ((((N:ℝ)⁻¹)^2:ℝ):ℂ) • (planar N - jz N) := by
  have ht : star (Spin.bare N) * Spin.bare N = planar N - jz N := by
    rw [Spin.bare_star]
    exact QuarticThermal.intensity N
  rw [Spin.plane,one_mul,RotationSpectrum.Radius.star_const,Complex.star_def,map_inv₀,
    Complex.conj_ofReal,GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,smul_smul,
    ht,Complex.ofReal_pow,Complex.ofReal_inv,sq]

theorem row_eq (b : (system J Jz P).Frame) (i : b.ι) :
    row b i = ((N:ℝ)⁻¹)^2 * (expval (planar N) (b.B i) - b.charge i) := by
  have hh : expval (jz N) (b.B i) = b.charge i :=
    level_expval _ _ _ (b.B.norm_eq_one i) (b.hq i)
  rw [row,show (∑ j, b.strength i j) =
    expval (star (Spin.plane N 1)*Spin.plane N 1) (b.B i) from b.square _ i,
    plane_product,eval_scalar,eval_sub,hh]

theorem col_row (b : (system J Jz P).Frame) (i : b.ι) :
    col b i - row b i = 2 * step N ^ 3 * charge b i := by
  have hh : expval (jz N) (b.B i) = b.charge i :=
    level_expval _ _ _ (b.B.norm_eq_one i) (b.hq i)
  have he : Spin.plane N 1*star (Spin.plane N 1)-star (Spin.plane N 1)*Spin.plane N 1 =
      ((((N:ℝ)⁻¹)^2:ℝ):ℂ) • (jz N+jz N) := by
    rw [Spin.bracket,one_mul,Complex.ofReal_pow,Complex.ofReal_inv]
  rw [row,col,show (∑ j, b.strength i j) =
    expval (star (Spin.plane N 1)*Spin.plane N 1) (b.B i) from b.square _ i,
    show (∑ j, b.strength j i) =
    expval (Spin.plane N 1*star (Spin.plane N 1)) (b.B i) from b.reverse_square _ i,
    ←eval_sub,he,eval_scalar,QuarticThermal.form_add,hh,charge,←step_sq]
  ring

theorem row_error (b : (system J Jz P).Frame) (hn : 0 < N) (i : b.ι) (m : ℝ) :
    row b i-m^2 = step N * expval (radial N m) (b.B i) -
      step N^2 * charge b i^2 - step N^3 * charge b i := by
  have hq : expval ((jz N)^2) (b.B i) = b.charge i^2 := by
    have hh : jz N (b.B i) = (b.charge i:ℂ) • b.B i := b.hq i
    apply level_expval _ _ _ (b.B.norm_eq_one i)
    rw [sq,mul_apply_eq_comp,hh,map_smul,hh,smul_smul,Complex.ofReal_pow,sq]
  rw [row_eq,radial,eval_scalar,spinError,eval_sub,
    show casimir N = planar N + (jz N)^2 from rfl,QuarticThermal.form_add,hq,eval_scalar,
    eval_one,b.B.norm_eq_one,one_pow,mul_one,charge,pow_succ (step N) 2,
    mul_pow,←mul_assoc (step N) (step N / N),←mul_div_assoc,←sq,step_sq]
  field_simp
  linear_combination b.charge i * step_normal hn

theorem row_error_sq (b : (system J Jz P).Frame) (hn : 0 < N) (i : b.ι) (m : ℝ) :
    (row b i-m^2)^2 ≤ 3*step N^2 * (expval ((radial N m)^2) (b.B i) + 2*charge b i^2) := by
  have hs : expval (radial N m) (b.B i)^2 ≤ expval ((radial N m)^2) (b.B i) := by
    rw [hermitian_form_sq (radial_symm N m)]
    exact (sq_le_sq.mpr ((Complex.abs_re_le_norm _).trans
      ((norm_inner_le_norm _ _).trans_eq (by rw [b.B.norm_eq_one,one_mul,abs_norm]))))
  have ht := pow_le_pow_left₀ (mul_nonneg (step_pos hn).le (abs_nonneg _)) (charge_size b hn i) 2
  rw [mul_pow,sq_abs] at ht
  have hv : step N ^ 4 ≤ 1 := pow_le_one₀ (step_pos hn).le (step_le hn)
  have hh (x y z : ℝ) : (x-y-z)^2 ≤ 3*(x^2+y^2+z^2) := by
    nlinarith only [sq_nonneg (x+y),sq_nonneg (x+z),sq_nonneg (y-z)]
  rw [row_error b hn]
  apply (hh _ _ _).trans
  have h₁ : 0 ≤ step N^2 * charge b i^2 := by positivity
  linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg (step N)),
    mul_le_mul_of_nonneg_left ht h₁,mul_le_mul_of_nonneg_left hv h₁,h₁]

theorem row_mean_sq (b : (system J Jz P).Frame) (hn : 0 < N) (m β : ℝ) :
    (∑ i, b.prob β i * (row b i-m^2)^2) ≤ 3*step N^2 *
      (mean (base (xxz 0 J Jz P) β) ((radial N m)^2) + 2*moment b β 2) := by
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (row_error_sq b hn i m) (b.prob_pos β i).le
  rw [base_mean (ferro_symm _ _ _)]
  change _ ≤ 3*step N^2 * (gibbs (system J Jz P).H ((radial N m)^2) β + _)
  rw [b.weighted,moment]
  simpa only [mul_left_comm (b.prob β _) (3*step N^2),←Finset.mul_sum,mul_add,
    Finset.sum_add_distrib,mul_left_comm (b.prob β _) 2] using hh

theorem row_weighted_sq (b : (system J Jz P).Frame) (hn : 0 < N) (hz : 0 < z)
    (h : ∑ i, b.prob β i * Real.exp (z * charge b i ^ 2) ≤ Real.exp (D*rate P))
    (hm : 0 ≤ m) (hm' : m < 1/2) :
    (∑ i, b.prob β i * (charge b i ^ 2 * (row b i-m^2)^2)) ≤
      cost D z * rate P * (∑ i, b.prob β i * (row b i-m^2)^2) + cost D z * step N ^ 2 := by
  refine weighted_moment b hn hz h (fun i => (row b i-m^2)^2)
    (fun _ => sq_nonneg _) (fun i => ?_)
  rw [←sq_abs]
  apply pow_le_one₀ (abs_nonneg _)
  exact abs_le.mpr ⟨by linarith only [row_nonneg b i,pow_le_one₀ hm (by linarith only [hm'] : m ≤ 1) (n:=2)],by linarith only [row_one b hn i,sq_nonneg m]⟩

end Squeezing.GraphEnergy.Gaussian
