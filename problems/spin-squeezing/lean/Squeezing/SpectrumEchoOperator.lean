module

public import Squeezing.SpectrumEcho

@[expose] public section

/-!
# Thermal echoes of the physical spin operator
-/

noncomputable section
namespace Squeezing.RotationSpectrum
open Filter
open scoped Topology

open ChainOperators GuardHilbert Conjecture HybridGibbs
open scoped InnerProductSpace
variable {N : ℕ} {r ε β : ℝ}

namespace Magnet

variable (m : Magnet N)

open Mixed (propagator)
open ChargeWave

/-- Compare spin motion at time t with a phase proportional to the
initial charge. The order of the factors in this expression matters. -/
def compare (T : Op N) (t θ : ℝ) :=
  star (propagator m.H t)*T*propagator m.H t-T*propagator m.Q (-θ)

def echo (T : Op N) (β t θ : ℝ) := gibbs m.H
  (star (m.compare T t θ)*m.compare T t θ) β

def intensity (T : Op N) (β : ℝ) := gibbs m.H (star T*T) β

namespace Frame

variable {m} (b : m.Frame)

theorem charge_evolution (i : b.ι) (θ : ℝ) :
    propagator m.Q (-θ) (b.B i) = phase (θ*b.charge i) • b.B i := by
  apply exp_eigen
  change (-Complex.I*((-θ:ℝ):ℂ)) • m.Q (b.B i) = _
  rw [b.hq,smul_smul]
  congr 1
  push_cast
  ring

theorem comparison_entry (i j : b.ι) (T : Op N) (t θ : ℝ) :
    b.entry (m.compare T t θ) i j =
      (phase (t*(b.E j-b.E i))-phase (θ*b.charge i))*b.entry T i j := by
  change ⟪b.B j,star (propagator m.H t) (T (propagator m.H t (b.B i))) -
      T (propagator m.Q (-θ) (b.B i))⟫_ℂ = _
  rw [inner_sub_right,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right,b.propagate,b.propagate,b.charge_evolution,
    map_smul,map_smul,inner_smul_left,inner_smul_right,inner_smul_right,←mul_assoc]
  have h : (starRingEnd ℂ) (phase (-t*b.E j)) = phase (t*b.E j) := by
    rw [phase,phase,←Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal]
    push_cast
    congr 1
    ring
  rw [h,←phase_add,show t*b.E j + -t*b.E i = t*(b.E j-b.E i) by ring,sub_mul]
  rfl

variable (hβ : 0 < β) (hr : 0 < r) (he : 0 < ε)

theorem echo_eq (u : ℝ) :
    (b.data hβ hr he).law.echo u =
      r * m.echo m.A β (u*(β/(r*ε))) (u*ε) := by
  rw [Law.echo,Gibbs.average,echo,b.forward,Finset.mul_sum]
  refine Finset.sum_congr rfl fun (i : b.ι) _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun (j : b.ι) _ => ?_
  change r*b.prob β i*‖b.entry m.A i j‖^2 *
    ‖phase (u*(β/(r*ε)*(b.E j-b.E i)))-phase (u*(ε*b.charge i))‖^2 = _
  rw [b.comparison_entry,norm_mul,mul_pow,←mul_assoc u,←mul_assoc u]
  ring

theorem axial :
    (b.data hβ hr he).law.axial ≤ ‖m.A‖^2 * (r*(b.data hβ hr he).moment) := by
  let g := b.data hβ hr he
  change g.law.avg (fun i => g.law.charge i^2) ≤ _
  rw [g.charge_avg (fun q => q^2),Gibbs.moment,Finset.mul_sum,Finset.mul_sum]
  have hrow (i : b.ι) : g.row i ≤ ‖m.A‖^2 := by
    change (b.data hβ hr he).row i ≤ _
    apply (b.row hβ hr he i).trans_le
    rw [expval_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) ((m.A.le_opNorm _).trans_eq
      (by rw [b.B.norm_eq_one,mul_one])) 2
  refine Finset.sum_le_sum fun i _ => ?_
  calc
    _ ≤ r*g.p i*‖m.A‖^2*g.q i^2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hrow i) (mul_nonneg hr.le (g.prob i))) (sq_nonneg _)
    _ = _ := by change _ = ‖m.A‖^2 * (r * (g.p i*g.q i^2));ring

end Frame

theorem echo_nonneg (T : Op N) (β t θ : ℝ) : 0 ≤ m.echo T β t θ := by
  rw [echo,m.frame.forward]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (m.frame.prob_pos _ _).le (sq_nonneg _)

end Magnet

end Squeezing.RotationSpectrum
