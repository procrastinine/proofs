module

public import Kpz.Profile.WavePainleveEvolutionPhysicalSmooth
public import Kpz.Profile.WavePainleveEvolutionDifferentiate

/-!
# KP-II in divergence form

Differentiating twice in the auxiliary coordinate gives the nonlinear
equation for the logarithmic family and its linearization about −Q
for the spin density.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Kpz.Profile.Painleve.Evolution

def KP (f : ℝ → ℝ → ℝ → ℝ) (t x r : ℝ) :=
  deriv (fun z => deriv (fun u => f u x z) t + f t x z * deriv (f t x) z +
    iteratedDeriv 3 (f t x) z / 12) r + iteratedDeriv 2 (fun v => f t v r) x

variable {T : Tilt} {H F : ℝ → ℝ} {A B t : ℝ}
  (hw : Weight T.q 1 H F) (ht : 0 < t) (x r : ℝ)

include ht

theorem linear_KP (T : Tilt) :
    deriv (fun z => deriv (fun u => rho T u x z) t + iteratedDeriv 3 (rho T t x) z / 12 -
      deriv (fun w => Q T t x w * rho T t x w) z) r +
    iteratedDeriv 2 (fun v => rho T t v r) x = 0 := by
  let J := fun z => -(Q T t x z * rho T t x z)
  have hd (z : ℝ) := (Q_auxiliary ht x z T).mul (rho_auxiliary T ht x z)
  have hj : Differentiable ℝ J := fun z => (hd z).neg.differentiableAt
  have he (z : ℝ) : deriv (fun u => deriv (g T u x) z) t + J z +
      iteratedDeriv 4 (g T t x) z / 12 + iteratedDeriv 2 (fun v => g T t v z) x = 0 := by
    have h := linearized_equation T ht x z
    rw [g_second T ht x] at h
    unfold J
    linear_combination h
  have h := differentiate_potential (L:=g T) (regular_g_position ht · · T)
    (fun z => regular_g_time ht x z T) hj he r
  have ht' (z : ℝ) :
      deriv (fun u => iteratedDeriv 2 (g T u x) z) t = deriv (fun u => rho T u x z) t := by
    apply EventuallyEq.deriv_eq
    filter_upwards [lt_mem_nhds ht] with u hu
    rw [g_second T hu]
  have hj' (z : ℝ) : deriv J z = -deriv (fun w => Q T t x w * rho T t x w) z :=
    (hd z).differentiableAt.hasDerivAt.neg.deriv
  simp only [ht',hj',g_second T ht] at h
  rw [show (fun z => deriv (fun u => rho T u x z) t + iteratedDeriv 3 (rho T t x) z / 12 -
      deriv (fun w => Q T t x w * rho T t x w) z) =
      (fun z => deriv (fun u => rho T u x z) t +
        -deriv (fun w => Q T t x w * rho T t x w) z + iteratedDeriv 3 (rho T t x) z / 12)
        by funext z; ring]
  exact h

include hw

/-- The complete nonlinear KP-II equation for the whole logarithmic
family, including the stationary endpoint. -/
theorem kp_equation (h : Admissible A B) : KP (phi T F A B) t x r = 0 := by
  let J := fun z => (phi T F A B t x z)^2/2
  have hd (z : ℝ) : HasDerivAt J (phi T F A B t x z * deriv (phi T F A B t x) z) z := by
    refine (((log_third hw h ht x z).differentiableAt.hasDerivAt.pow 2).div_const
      2).congr_deriv ?_
    ring
  have he := differentiate_potential (L:=logTau T F A B)
    (regular_log_position hw h ht)
    (fun z => regular_log_time hw h ht x z)
    (fun z => (hd z).differentiableAt) (fun z => potential_equation hw ht x z h) r
  simp only [show deriv J = (fun z => phi T F A B t x z * deriv (phi T F A B t x) z)
    from funext (fun z => (hd z).deriv)] at he
  exact he

theorem finite_KP {b : ℝ} (hb : 0 ≤ b) : KP (phi T F 1 b) t x r = 0 :=
  kp_equation hw ht x r (finite_parameter hb)

theorem stationary_KP : KP (phi T F 0 1) t x r = 0 :=
  kp_equation hw ht x r stationary_parameter

end Kpz.Profile.Painleve.Evolution
