module

public import Squeezing.SharpPressureDecomposition
public import Squeezing.GraphEnergySharpFlat
public import Squeezing.WardPreparedMean

@[expose] public section

/-!
# A bound on the quantum excess in every pair of axes

In a large spatial mode the difference between quantum and classical
energy is exactly a covariance of spin components. The same three
component variances therefore bound all equal or mixed axes, including
when several interactions share the uniform mode.
-/

noncomputable section
namespace Squeezing.SharpPressure

open ChainOperators GuardHilbert GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField
open HybridCasimir HybridGibbs Mixed MixedNoise SpinTraces OAT ThermalQuench Exchange
open GibbsSymmetry Velocity.Pointer
open Finset hiding diag

variable {N : ℕ} {σ U V : Op N} {A B : Single} {D : ℝ} {T : Mat N}
  {ι : Type} [Fintype ι]

theorem centered_identity (d : Density σ) (hu : star U = U) (V : Op N) :
    mean σ (star (U - (mean σ U:ℂ) • 1)*(V - (mean σ V:ℂ) • 1)) = cov σ U V := by
  rw [star_sub U ((mean σ U:ℂ) • (1:Op N)),star_smul,Complex.star_def,Complex.conj_ofReal,
    star_one,hu,sub_mul,mul_sub,mul_sub,mul_scalar,scalar_mul,scalar_mul,mul_scalar,
    mul_one,one_mul,one_mul,mean_sub,mean_sub,mean_sub,mean_scale,mean_scale,mean_scale,
    mean_scale,mean_one d.trace,cov]
  ring

theorem covariance_amgm (d : Density σ) (hu : star U = U) (hv : star V = V) :
    |cov σ U V| ≤ (cov σ U U + cov σ V V)/2 := by
  let X := U - (mean σ U:ℂ) • 1
  let Y := V - (mean σ V:ℂ) • 1
  rw [←centered_identity d hu V,←centered_identity d hu U,←centered_identity d hv V,
    ←Ward.prepared_sq d.positive,←Ward.prepared_sq d.positive]
  refine (Ward.prepared_inner d.positive).trans ?_
  change Ward.prepared σ X * Ward.prepared σ Y ≤
    (Ward.prepared σ X^2 + Ward.prepared σ Y^2)/2
  linarith only [sq_nonneg (Ward.prepared σ X - Ward.prepared σ Y)]

def surplus (σ : Op N) (A B : Single) (T : Mat N) :=
  ∑ i, ∑ j, T i j * difference σ A B i j

theorem surplus_eq (σ : Op N) (A B : Single) (T : Mat N) :
    surplus σ A B T = mean σ (Sharp.bilinear A B T) -
      Sharp.coupling T (mag σ A) (mag σ B)/4 := by
  simp only [surplus,difference,Sharp.bilinear,Sharp.coupling,mean_sum,mean_scale,
    Finset.sum_div,mul_sub,mul_div_assoc,Finset.sum_sub_distrib]

theorem surplus_add (σ : Op N) (A B : Single) (T W : Mat N) :
    surplus σ A B (T+W) = surplus σ A B T + surplus σ A B W := by
  simp only [surplus,Matrix.add_apply,add_mul,sum_add_distrib]

theorem surplus_mode (σ : Op N) (A B : Single) (v : Fin N → ℝ) :
    surplus σ A B (Matrix.vecMulVec v v) = cov σ (GraphEnergy.row A v) (GraphEnergy.row B v) := by
  rw [cov,Sharp.mean_row,Sharp.mean_row]
  simp only [surplus,Matrix.vecMulVec_apply,GraphEnergy.row,Finset.sum_mul,Finset.mul_sum,
    scalar_mul,mul_scalar,mean_sum,mean_scale,div_mul_div_comm,Finset.sum_div,
    ←sum_sub_distrib,difference]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem surplus_sum (σ : Op N) (A B : Single) (v : ι → Fin N → ℝ) (e : ι → ℝ) :
    surplus σ A B (∑ k, e k • Matrix.vecMulVec (v k) (v k)) =
      ∑ k, e k * cov σ (GraphEnergy.row A (v k)) (GraphEnergy.row B (v k)) := by
  simp only [←surplus_mode,surplus,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    sum_mul,mul_sum,mul_assoc]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]

theorem fluct_total (d : Density σ) (ha : Axis A) (v : ι → Fin N → ℝ) :
    Sharp.fluct σ A v ≤ Sharp.total (fun C => Sharp.fluct σ C v) := by
  have hx := Sharp.fluct_nonneg d x_axis v
  have hy := Sharp.fluct_nonneg d y_axis v
  have hz := Sharp.fluct_nonneg d z_axis v
  rw [Sharp.total]
  rcases ha with rfl|rfl|rfl <;> linarith

theorem surplus_bound (d : Density σ) (ha : Axis A) (hb : Axis B)
    (v : ι → Fin N → ℝ) (e : ι → ℝ) (hd : 0 ≤ D) (he : ∀ i, |e i| ≤ D) :
    surplus σ A B (∑ k, e k • Matrix.vecMulVec (v k) (v k)) ≤
      D * Sharp.total (fun C => Sharp.fluct σ C v) := by
  rw [surplus_sum]
  refine le_trans (b:=D * ((Sharp.fluct σ A v + Sharp.fluct σ B v)/2)) ?_
    (mul_le_mul_of_nonneg_left (by linarith only [fluct_total d ha v,fluct_total d hb v]) hd)
  rw [Sharp.fluct,Sharp.fluct,←sum_add_distrib,sum_div,mul_sum]
  refine sum_le_sum fun i _ => ?_
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul (he i) (covariance_amgm d (ha.row_star _) (hb.row_star _)) (abs_nonneg _) hd

theorem surplus_uniform (d : Density σ) (ha : Axis A) (hb : Axis B) (r : ℝ) :
    surplus σ A B (r • uniform N) ≤
      |r| * Sharp.total (fun C => Sharp.fluct σ C (Sharp.flat N)) := by
  have hv := surplus_bound d ha hb (Sharp.flat N) (fun _ => r) (abs_nonneg r) (fun _ => le_rfl)
  have he : ∑ i : Unit, r • Matrix.vecMulVec (Sharp.flat N i) (Sharp.flat N i) =
      r • uniform N := by
    rw [Fintype.sum_unique]
    change r • Matrix.vecMulVec (Sharp.flat N ()) (Sharp.flat N ()) = _
    congr 1
    ext i j
    exact Sharp.flat_prod N i j
  rw [he] at hv
  exact hv

theorem Decomposition.excess (h : Decomposition T D)
    (d : Density σ) (ha : Axis A) (hb : Axis B) (a r : ℝ) :
    mean σ (Sharp.bilinear A B (r • uniform N + T)) ≤
      Sharp.coupling (r • uniform N + T) (mag σ A) (mag σ B)/4 +
      shortfall d a/4 + diag T + 256*frob T +
      |r| * Sharp.total (fun C => Sharp.fluct σ C (Sharp.flat N)) +
      D * Sharp.total (fun C => Sharp.fluct σ C h.mode) := by
  have hs : surplus σ A B h.small ≤ shortfall d a/4 + diag T + 256*frob T := by
    rw [surplus_eq]
    linarith only [h.cut.bilinear d ha hb a,h.diag_le,h.frob_le]
  have hm := surplus_bound d ha hb h.mode h.eigen h.nonneg h.bound
  have hh := add_le_add (surplus_uniform d ha hb r) (add_le_add hs hm)
  rw [←surplus_add,←h.reconstruct,←surplus_add,surplus_eq] at hh
  linarith only [hh]

end Squeezing.SharpPressure
