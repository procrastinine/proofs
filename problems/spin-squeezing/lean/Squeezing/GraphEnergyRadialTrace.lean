module

public import Squeezing.GraphEnergyRadialObservable
public import Squeezing.BinomialMoment

@[expose] public section

/-!
# Unnormalized second and fourth moments of the simultaneous spin measurement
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

open HybridQuench GibbsSymmetry
variable {D : Op N} {i j k l : Fin N}

open SpinBath

theorem profile_trace (N : ℕ) (a : ℝ → ℝ) :
    (basisTrace (Axial.profile N a)).re = ∑ x : Config N, a (bathCharge x / 2) := by
  simp [basisTrace,Axial.profile_apply,Complex.re_sum]

theorem axial_trace (hn : 0 < N) :
    (basisTrace (component Z (uniform N))).re = (2:ℝ)^N / 4 := by
  rw [component_uniform,←z_halfSpin,←Axial.profile_quadratic,profile_trace,←Finset.mul_sum]
  have hh := (div_eq_iff (by positivity : (2:ℝ)^N ≠ 0)).mp (BinomialMoment.second N)
  have hN : (0:ℝ) < N := by exact_mod_cast hn
  rw [hh]
  field_simp

theorem axial_fourth (hn : 0 < N) :
    mean (component Z (uniform N)) (component Z (uniform N)) ≤ 3*(2:ℝ)^N / 16 := by
  let A := component Z (uniform N)
  have he : A * A = Axial.profile N (fun q => ((N:ℝ)⁻¹)^2 * q^4) := by
    unfold A
    rw [component_uniform,←z_halfSpin,←Axial.profile_quadratic]
    apply ContinuousLinearMap.ext
    intro v
    apply PiLp.ext
    intro x
    rw [mul_apply_eq_comp,Axial.profile_apply,Axial.profile_apply,Axial.profile_apply]
    push_cast
    ring
  change (basisTrace (A*A)).re ≤ _
  rw [he,profile_trace,←Finset.mul_sum]
  have hh := (div_le_iff₀ (by positivity : (0:ℝ)<2^N)).mp (BinomialMoment.even hn 2)
  norm_num [BinomialMoment.C] at hh
  have hN : (0:ℝ) < N := by exact_mod_cast hn
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq ?_
  field_simp

theorem local_axial (i : Fin N) : Commute (localOp Z i) (component Z (uniform N)) := by
  rw [component_uniform,halfSpin,sumLocal]
  refine commute_scale ((commute_scale (Commute.sum_right _ _ _ fun j _ => ?_) _).pow_right 2) _
  by_cases h : i=j
  · rw [h]
    exact Commute.refl _
  · exact site_commute Z Z i j h

theorem axial_pair (ha : Anticommute Z A) (h : i ≠ j) :
    mean (component Z (uniform N)) (site A i * site A j) = 0 := by
  rw [site,site,scalar_mul,mul_scalar,Mixed.mean,mul_scalar,mul_scalar,trace_smul,
    trace_smul,cyclic,mul_assoc,trace_anti (z_axis.square i) (ha i)
      ((site_commute Z A i j h).mul_right (local_axial i))]
  simp

theorem axial_transverse (hn : 0 < N) (hA : Axis A) (ha : Anticommute Z A) :
    mean (component Z (uniform N)) (component A (uniform N)) = (2:ℝ)^N / 16 := by
  let D := component Z (uniform N)
  have he (i : Fin N) :
      (∑ j, mean D (((uniform N i j:ℝ):ℂ) • (site A i * site A j))) =
        (N:ℝ)⁻¹ * ((2:ℝ)^N / 16) := by
    rw [Finset.sum_eq_single i]
    · rw [uniform_apply,mean_scale,site_variance D hA,Mixed.mean,mul_one]
      unfold D
      rw [axial_trace hn]
      ring
    · intro j _ hj
      rw [mean_scale,show mean D (site A i * site A j) = 0 from axial_pair ha hj.symm,mul_zero]
    · simp
  have hN : (0:ℝ) < N := by exact_mod_cast hn
  change mean D _ = _
  simp only [component,mean_sum,he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,←mul_assoc,mul_inv_cancel₀ hN.ne',one_mul]

theorem axial_total (hn : 0 < N) :
    mean (component Z (uniform N)) (V (uniform N) (uniform N) (uniform N)) ≤
      5*(2:ℝ)^N / 16 := by
  rw [V,mean_add,mean_add,axial_transverse hn x_axis zx_anti,
    axial_transverse hn y_axis (reverse_anti yz_anti)]
  linarith only [axial_fourth hn]

theorem finite_resolution (N : ℕ) : ∑ l : Fin (N+1), GraphSpin.P N l.val = 1 := by
  rw [Fin.sum_univ_eq_sum_range (GraphSpin.P N),P_sum]

theorem uniform_spin_sum (N : ℕ) :
    ∑ l : Fin (N+1), ((GraphSpin.value N l.val/N:ℝ):ℂ) • GraphSpin.P N l.val =
      V (uniform N) (uniform N) (uniform N) := by
  have hh := congrArg (fun T : Op N => T * V (uniform N) (uniform N) (uniform N))
    (finite_resolution N)
  simp only [Finset.sum_mul,one_mul] at hh
  refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) hh
  rw [V_uniform,mul_scalar,P_casimir,smul_smul,div_eq_inv_mul,Complex.ofReal_mul]

theorem sum_rank (f : (system J Jz P).Frame) :
    ∑ l : Fin (N+1), ∑ i, ‖GraphSpin.P N l.val (f.B i)‖^2 = (2:ℝ)^N := by
  have hh := congrArg (fun T : Op N => (basisTrace T).re) (finite_resolution N)
  simp only [trace_sum,Complex.re_sum,trace_identity] at hh
  simp only [←projection_mass,expval,←Complex.re_sum,←Ward.trace_basis]
  rw [Complex.re_sum]
  exact hh.trans (by rw [show (2:ℂ)^N = ((2^N:ℝ):ℂ) by push_cast; rfl,
    Complex.ofReal_re])

theorem projection_charge_trace (f : (system J Jz P).Frame) (l : Fin (N+1)) :
    mean (component Z (uniform N)) (GraphSpin.P N l.val) =
      ∑ i, charge f i^2 * ‖GraphSpin.P N l.val (f.B i)‖^2 := by
  rw [Mixed.mean,cyclic,Ward.trace_basis _ f.B,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_apply_eq_comp,charge_square f,map_smul,inner_smul_right,Complex.re_ofReal_mul,
    ←projection_mass,expval]

theorem sum_charge (f : (system J Jz P).Frame) (hn : 0 < N) :
    ∑ l : Fin (N+1), ∑ i, charge f i^2 * ‖GraphSpin.P N l.val (f.B i)‖^2 =
      (2:ℝ)^N/4 := by
  simp only [←projection_charge_trace f,←mean_sum,finite_resolution]
  rw [Mixed.mean,mul_one,axial_trace hn]

theorem sum_long (f : (system J Jz P).Frame) (hn : 0 < N) :
    ∑ l : Fin (N+1), ∑ i, GraphSpin.value N l.val/N *
      (charge f i^2 * ‖GraphSpin.P N l.val (f.B i)‖^2) ≤ 5*(2:ℝ)^N/16 := by
  simp only [←Finset.mul_sum,←projection_charge_trace f,←mean_scale,←mean_sum,uniform_spin_sum]
  exact axial_total hn


end Squeezing.GraphEnergy.Radial
