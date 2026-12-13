module

public import Squeezing.GraphEnergyRadialComponent
public import Squeezing.GraphEnergyGaussianParameters

@[expose] public section

/-!
# The uniform spin length differs from energy by a small thermal observable
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open Conjecture Exchange CollectiveTraces QuarticThermal QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι]

open MeanField Sharp
open WeightedTorque (bound_single bounds_pair prefactor logZ_bounds mismatch_thermal)
open HybridGibbs Mixed MixedNoise Velocity.Pointer ProductEnergy GraphDynamics
open Layer.Thermal (pressure Ordered)
variable {P : Mat N} {A : Single} {u v c m J Jz β t : ℝ}

open RotationSpectrum (Magnet)
open Gaussian (system tailCost)

theorem rms_diagonal {w : Magnet N} (f : w.Frame) (U : Op N) (β : ℝ) :
    rms (base w.H β) U ^ 2 = ∑ i, f.prob β i * ‖U (f.B i)‖^2 := by
  rw [ProductEnergy.rms,Ward.prepared_sq (Thermal.gibbs_density w.hH β).positive,
    base_mean w.hH,f.weighted]
  simp only [Magnet.expval_sq]

theorem charge_square (f : (system J Jz P).Frame) (i : f.ι) :
    component Z (uniform N) (f.B i) = ((Gaussian.charge f i ^ 2:ℝ):ℂ) • f.B i := by
  have he : jz N (f.B i) = (f.charge i:ℂ) • f.B i := f.hq i
  rw [component_uniform,←z_halfSpin,smul_apply,sq,mul_apply_eq_comp,he,map_smul,he,
    smul_smul,smul_smul,Gaussian.charge,mul_pow,Gaussian.step_sq]
  push_cast
  rw [sq,mul_assoc]

theorem charge_rms_sq (f : (system J Jz P).Frame) (β : ℝ) :
    rms (base (xxz 0 J Jz P) β) (component Z (uniform N)) ^ 2 = Gaussian.moment f β 4 := by
  change rms (base (system J Jz P).H β) _ ^ 2 = _
  rw [rms_diagonal f,Gaussian.moment]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [charge_square f,norm_smul,Complex.norm_real,Real.norm_eq_abs,f.B.norm_eq_one,
    mul_one,sq_abs,←pow_mul]

theorem charge_rms (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β) (hm : Phase (β*J/2) m) :
    rms (base (xxz 0 J Jz P) β) (component Z (uniform N)) ≤
      (2*tailCost J Jz β c + 1) * rate P := by
  have ha := half_pos (mul_pos hβ (sub_pos.mpr hj))
  have hk : 0 ≤ tailCost J Jz β c := by unfold tailCost Gaussian.cost; positivity
  have hr := zero_le_one.trans (rate_one hn P)
  let f := (system J Jz P).frame
  apply (sq_le_sq₀ Ward.prepared_nonneg (by positivity)).mp
  rw [charge_rms_sq f,mul_pow]
  refine (Gaussian.fourth_moment f hn ha
    (Gaussian.axial_moment f h hg hn hc hβ hz hj hm ha.le le_rfl)).trans ?_
  change (2*tailCost J Jz β c^2 + tailCost J Jz β c)*_ ≤ _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  linarith only [hk,sq_nonneg (tailCost J Jz β c)]

def difference (P : Mat N) (J Jz : ℝ) :=
  coupling P J Jz - (J:ℂ) • V (uniform N) (uniform N) (uniform N)

theorem difference_split (P : Mat N) (J Jz : ℝ) :
    difference P J Jz =
      ((J:ℂ) • (component X (P-uniform N) + component Y (P-uniform N)) +
        (Jz:ℂ) • component Z (P-uniform N)) -
      ((J-Jz:ℝ):ℂ) • component Z (uniform N) := by
  rw [difference,generator,plane,V,sub_eq_add_neg P]
  simp only [component_add,component_neg,Complex.ofReal_sub]
  module

def diffCost (J Jz β c : ℝ) :=
  (2*J+Jz)*rmsCost J Jz β c + (J-Jz)*(2*tailCost J Jz β c+1)

theorem difference_rms (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β) (hm : Phase (β*J/2) m) :
    rms (base (xxz 0 J Jz P) β) (difference P J Jz) ≤ diffCost J Jz β c * rate P := by
  have hd := (Thermal.gibbs_density (ferro_symm J Jz P) β).positive
  have hJ := hz.trans_lt hj
  have ha := axis_rms h hg hn hc hz hj hβ hm x_axis
  have hb := axis_rms h hg hn hc hz hj hβ hm y_axis
  have hv := axis_rms h hg hn hc hz hj hβ hm z_axis
  have hq := charge_rms h hg hn hc hz hj hβ hm
  rw [difference_split]
  refine (Ward.prepared_sub hd).trans ((add_le_add_left (Ward.prepared_add hd) _).trans ?_)
  simp only [Ward.prepared_smul hd,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hJ,
    abs_of_nonneg hz,abs_of_pos (sub_pos.mpr hj)]
  refine (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left ((Ward.prepared_add hd).trans (add_le_add ha hb)) hJ.le)
    (mul_le_mul_of_nonneg_left hv hz))
    (mul_le_mul_of_nonneg_left hq (sub_pos.mpr hj).le)).trans_eq ?_
  rw [diffCost]
  ring


end Squeezing.GraphEnergy.Radial
