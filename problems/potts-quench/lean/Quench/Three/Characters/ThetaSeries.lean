module

public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Quench.Three.Characters.Model

/-!
# Theta sums on a residue class and their normalized quotients
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Modular

open Complex hiding eta
open scoped Real
open FourPhase ModularForm

variable {z : ℂ}

def turn (x : ℝ) (z : ℂ) := exp (2 * π * I * (x:ℂ) * z)

theorem turn_add (x y : ℝ) (z : ℂ) : turn (x + y) z = turn x z * turn y z := by
  rw [turn,turn,turn,ofReal_add,mul_add,add_mul,exp_add]

theorem turn_sub (x y : ℝ) (z : ℂ) : turn (x - y) z = turn x z / turn y z := by
  rw [turn,turn,turn,ofReal_sub,mul_sub,sub_mul,exp_sub]

theorem turn_int (n : ℤ) : turn n 1 = 1 := by
  rw [turn,mul_one,ofReal_intCast,mul_comm,exp_int_mul_two_pi_mul_I]

theorem turn_norm (x : ℝ) (z : ℂ) : ‖turn x z‖ = Real.exp (-(2*π) * x * z.im) := by
  rw [turn,norm_exp]
  congr 1
  simp [mul_re,mul_im]

def power (m : ℕ) (n : ℤ) : ℝ := ((60:ℝ)*n+m)^2/120

def theta (m : ℕ) (z : ℂ) := ∑' n : ℤ, turn (power m n) z

def strand (m : ℕ) (z : ℂ) := theta m z / eta z

theorem theta_term (m : ℕ) (n : ℤ) (z : ℂ) :
    turn (power m n) z = turn (power m 0) z * jacobiTheta₂_term n (m*z) (60*z) := by
  rw [turn,turn,jacobiTheta₂_term,← exp_add]
  congr 1
  unfold power
  push_cast
  ring

theorem theta_eq (m : ℕ) (z : ℂ) :
    theta m z = turn (power m 0) z * jacobiTheta₂ (m*z) (60*z) := by
  rw [theta,jacobiTheta₂,← tsum_mul_left]
  exact tsum_congr fun n => theta_term m n z

theorem theta_summable (m : ℕ) (hz : 0 < z.im) :
    Summable (fun n : ℤ => turn (power m n) z) := by
  have h : 0 < ((60:ℂ)*z).im := by simpa using hz
  exact (((summable_jacobiTheta₂_term_iff (m*z) _).mpr h).mul_left (turn (power m 0) z)).congr
    (fun n => (theta_term m n z).symm)

theorem strand_diff (m : ℕ) (z : ℂ) (hz : 0 < z.im) : DifferentiableAt ℂ (strand m) z := by
  refine DifferentiableAt.div ?_ (differentiableAt_eta_of_mem_upperHalfPlaneSet hz) (eta_ne_zero hz)
  simp_rw [show theta m = fun x => turn (power m 0) x * jacobiTheta₂ (m*x) (60*x)
    from funext (theta_eq m)]
  have h : 0 < ((60:ℂ)*z).im := by simpa using hz
  have hu : DifferentiableAt ℂ (fun x : ℂ => ((m:ℂ)*x,60*x)) z := by fun_prop
  have hv := (hasFDerivAt_jacobiTheta₂ (m*z) h).differentiableAt.comp z hu
  exact DifferentiableAt.mul (by unfold turn;fun_prop) hv

theorem strand_reflect {m : ℕ} (hm : m ≤ 60) (z : ℂ) : strand (60-m) z = strand m z := by
  unfold strand theta
  rw [← (Equiv.subLeft (-1:ℤ)).tsum_eq (fun n => turn (power m n) z)]
  refine congrArg (· / eta z) (tsum_congr fun n => ?_)
  change turn (power (60-m) n) z = turn (power m (-1-n)) z
  congr 1
  unfold power
  rw [Nat.cast_sub hm]
  push_cast
  ring

def euler (z : ℂ) := ∏' n : ℕ, (1 - eta_q n z)

theorem eta_eq (z : ℂ) : eta z = turn (1/24) z * euler z := by
  rw [eta,Function.Periodic.qParam,turn,euler]
  push_cast
  congr 2
  ring

theorem euler_eq (z : ℂ) :
    euler z = ∏' n : ℕ, (1 - exp (2*π*I*z) ^ (n+1)) := by
  simp only [euler,eta_q_eq_pow]

theorem strand_T (m : ℕ) (z : ℂ) :
    strand m (z+1) = turn (power m 0-1/24) 1 * strand m z := by
  have ht (x : ℝ) : turn x (z+1) = turn x 1 * turn x z := by
    rw [turn,turn,turn,mul_add,add_comm,exp_add]
  have hp : theta m (z+1) = turn (power m 0) 1 * theta m z := by
    rw [theta,theta,← tsum_mul_left]
    refine tsum_congr fun n => ?_
    have h : power m n = power m 0 + ((30*n^2+m*n:ℤ) : ℝ) := by
      unfold power
      push_cast
      ring
    rw [ht,show turn (power m n) 1 = turn (power m 0) 1 by rw [h,turn_add,turn_int,mul_one]]
  have he : euler (z+1) = euler z := by
    rw [euler_eq,euler_eq,mul_add,mul_one,exp_add,exp_two_pi_mul_I,mul_one]
  rw [strand,strand,hp,eta_eq,eta_eq,he,ht,turn_sub,div_mul_div_comm]
  ring

end Quench.Potts.Three.Modular
end
