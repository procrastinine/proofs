module

public import Squeezing.GraphEnergyGaussianRotorSpin
public import Squeezing.GraphEnergyGaussianRotorDecay
public import Squeezing.WardPreparedMean

@[expose] public section

/-!
# From the commutator residual to the two-time correlation

The charge phase acts on the right of the raising operator. Its
error over time t is bounded by the initial velocity error times
|t| in the Gibbs seminorm. A second use of Cauchy–Schwarz removes
the initial raising intensity from the complex autocorrelation.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology
open ChargeWave GibbsSymmetry
variable {N : ℕ} {w : Magnet N} {β a r t ε : ℝ}

def correlation (w : Magnet N) (β t : ℝ) :=
  basisTrace (base w.H β * (star w.A*w.evolved t))

theorem echo_error (w : Magnet N) (β a t : ℝ) :
    prepared (base w.H β) (w.compare w.A t (t*(a/N))) ≤
      |t| * prepared (base w.H β) (driftError w a) := by
  have d := gibbs_density w.hH β
  let f := w.frame
  apply (sq_le_sq₀ prepared_nonneg (mul_nonneg (abs_nonneg _) prepared_nonneg)).mp
  rw [mul_pow,sq_abs,prepared_sq d.positive,prepared_sq d.positive,base_mean w.hH,
    base_mean w.hH,f.forward,f.forward,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [f.comparison_entry,drift_entry,norm_mul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,mul_pow,sq_abs]
  have hh := pow_le_pow_left₀ (norm_nonneg _)
    (phase_lipschitz (t*(f.E j-f.E i)) (t*(a/N)*f.charge i)) 2
  rw [sq_abs,mul_assoc t (a/N),←mul_sub,mul_pow] at hh
  rw [mul_assoc t (a/N)]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (sq_nonneg _))
    (f.prob_pos β i).le).trans_eq
  ring

theorem echo_bound (w : Magnet N) (β a t : ℝ) :
    w.echo w.A β t (t*(a/N)) ≤
      (|t| * prepared (base w.H β) (driftError w a))^2 := by
  have hh := pow_le_pow_left₀ prepared_nonneg (echo_error w β a t) 2
  rwa [prepared_sq (gibbs_density w.hH β).positive,base_mean w.hH] at hh

theorem charge_phase (w : Magnet N) (a t : ℝ) :
    NormedSpace.exp ((((t*a*step N*step N:ℝ):ℂ)*Complex.I) • w.Q) =
      propagator w.Q (-(t*(a/N))) := by
  rw [propagator,show t*a*step N*step N = t*(a/N) by
    rw [mul_assoc (t*a),←sq,step_sq];ring]
  push_cast
  rw [neg_mul_neg,mul_comm]

theorem correlation_bound (w : Magnet N) (β a t : ℝ) :
    ‖correlation w β t - characteristic w.H w.Q β (t*a*step N)‖ ≤
      ‖w.A‖*(|t| * prepared (base w.H β) (driftError w a)) + Real.sqrt (w.radial β) := by
  let ρ := base w.H β
  let U := propagator w.Q (-(t*(a/N)))
  let R := star w.A*w.A-1
  have d := gibbs_density w.hH β
  have hs : star R = R := by unfold R; rw [Radius.star_minus,star_mul,star_star,star_one]
  have hu : prepared ρ U = 1 := by
    have he : star U*U = 1 := (propagator_unitary w.hQ _).1
    rw [prepared,he,mean_one d.trace,Real.sqrt_one]
  have hr : prepared ρ R = Real.sqrt (w.radial β) := by
    rw [prepared,base_mean w.hH]
    rfl
  have hx := prepared_trace (A:=R) (B:=U) d.positive
  change ‖basisTrace (ρ*(star R*U))‖ ≤ prepared ρ R * prepared ρ U at hx
  rw [hs,hu,hr,mul_one] at hx
  have ht : star w.A*w.evolved t-U = star w.A*w.compare w.A t (t*(a/N)) + R*U := by
    change star w.A*w.evolved t-U = star w.A*(w.evolved t-w.A*U)+(star w.A*w.A-1)*U
    rw [mul_sub,sub_mul,one_mul,mul_assoc]
    abel
  rw [correlation,characteristic,charge_phase,←trace_sub,←mul_sub,ht,mul_add,trace_add]
  apply (norm_add_le _ _).trans
  exact add_le_add ((prepared_trace d.positive).trans
    (mul_le_mul (prepared_le_norm d.positive d.trace) (echo_error w β a t)
      prepared_nonneg (norm_nonneg _))) hx

theorem travel_correlation (w : Magnet N) (β t : ℝ) :
    w.travel β t = 2*(w.intensity w.A β - (correlation w β t).re) := by
  have hs : gibbs w.H (star (w.evolved t)*w.A) β = gibbs w.H (star w.A*w.evolved t) β := by
    rw [w.frame.weighted,w.frame.weighted]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [expval,mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
    rw [←inner_conj_symm (w.A _) (w.evolved t _),Complex.conj_re]
  have ht : gibbs w.H (star (w.evolved t)*w.evolved t) β = gibbs w.H (star w.A*w.A) β := by
    rw [w.frame.forward,w.frame.forward]
    simp only [w.frame.evolved_entry,norm_mul,norm_phase,one_mul]
  have hr : (correlation w β t).re = gibbs w.H (star w.A*w.evolved t) β := base_mean w.hH _ _
  rw [hr,Magnet.travel,Magnet.changeAt,Radius.star_minus,sub_mul,mul_sub,mul_sub,
    gibbs_sub,gibbs_sub,gibbs_sub,ht,hs,Magnet.intensity]
  ring

end Squeezing.GraphEnergy.Gaussian
