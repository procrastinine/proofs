module

public import Squeezing.GraphEnergyRadialProjection

@[expose] public section

/-!
# A mean square coupling of energy and measured spin length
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

open Gaussian (charge step level)
open GraphSpin (P_hermitian P_idem P_commute P_sum P_level P_casimir)

theorem coupling_eq (P : Mat N) (J Jz : ℝ) :
    coupling P J Jz = (-2:ℂ) • (system J Jz P).H := by
  rw [show (system J Jz P).H = xxz 0 J Jz P from rfl,xxz,MeanField.coupling]
  push_cast
  module

theorem projected_difference (f : (system J Jz P).Frame) (i : f.ι) (l : Fin (N+1)) :
    GraphSpin.P N l.val (difference P J Jz (f.B i)) =
      ((-2*f.E i - J*(GraphSpin.value N l.val / N):ℝ):ℂ) • GraphSpin.P N l.val (f.B i) := by
  rw [difference,coupling_eq,V_uniform,sub_apply,smul_apply,f.hE i,smul_apply,smul_apply,
    map_sub,map_smul,map_smul,map_smul,map_smul,←mul_apply_eq_comp,P_casimir,smul_apply]
  push_cast
  simp only [div_eq_mul_inv]
  module

theorem level_sub (f : (system J Jz P).Frame) (hn : 0 < N) (hJ : 0 < J) (hβ : 0 < β)
    (m : ℝ) (i : f.ι) (l : Fin (N+1)) :
    level N l.val m - energy f β J m i =
      -(step N/J)*(-2*f.E i - J*(GraphSpin.value N l.val / N)) := by
  rw [energy,point_eq hn,score,level]
  have hN : (0:ℝ) < N := by exact_mod_cast hn
  field_simp
  ring

theorem coupled_row (f : (system J Jz P).Frame) (hn : 0 < N) (hJ : 0 < J) (hβ : 0 < β)
    (m : ℝ) (i : f.ι) :
    ∑ l : Fin (N+1), weight f β i l * (level N l.val m - energy f β J m i)^2 =
      (step N/J)^2 * (f.prob β i * ‖difference P J Jz (f.B i)‖^2) := by
  rw [←resolution (difference P J Jz (f.B i)),Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [weight,level_sub f hn hJ hβ,projected_difference,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,mul_pow _ ‖_‖,sq_abs]
  ring

theorem coupled_sq (f : (system J Jz P).Frame) (h : Regular P 0) (hg : Gap P c)
    (hn : 0 < N) (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β)
    (hm : Phase (β*J/2) m) :
    ∑ i, ∑ l : Fin (N+1), weight f β i l * (level N l.val m - energy f β J m i)^2 ≤
      (diffCost J Jz β c / J * (step N * rate P))^2 := by
  simp only [coupled_row f hn (hz.trans_lt hj) hβ,←Finset.mul_sum,←rms_diagonal]
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ Ward.prepared_nonneg (difference_rms h hg hn hc hz hj hβ hm) 2)
    (sq_nonneg _)).trans_eq ?_
  ring


end Squeezing.GraphEnergy.Radial
