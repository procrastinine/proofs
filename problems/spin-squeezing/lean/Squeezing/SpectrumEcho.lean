module

public import Squeezing.SpectrumAliases

@[expose] public section

/-!
# A quantitative estimate from two charge-dependent phase comparisons
-/

noncomputable section
namespace Squeezing.RotationSpectrum
open Filter
open scoped Topology

open Real ChargeWave

namespace Echo

theorem compare (u z q : ℝ) :
    ‖phase (u*z)-phase (u*q)‖ = ‖phase (u*(z-q))-1‖ := by
  rw [show phase (u*z)-phase (u*q) = (phase (u*(z-q))-1)*phase (u*q) by
        rw [sub_mul,one_mul,←phase_add,mul_sub,sub_add_cancel],norm_mul,norm_phase,mul_one]

theorem upper (u z q : ℝ) : ‖phase (u*z)-phase (u*q)‖^2 ≤
    (u^2+4)*loss (z-q) := by
  rcases le_total 1 ((z-q)^2) with h|h
  · rw [loss,min_eq_left h]
    have hb := norm_sub_le (phase (u*z)) (phase (u*q))
    rw [norm_phase,norm_phase] at hb
    exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans (by nlinarith)
  rw [loss,min_eq_right h]
  apply (pow_le_pow_left₀ (norm_nonneg _) (phase_lipschitz _ _) 2).trans
  rw [sq_abs,←mul_sub,mul_pow]
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

theorem lower (z q : ℝ) :
    loss (z-q) ≤ 4*((1+|z-q|)*(‖phase (2*π*z)-phase (2*π*q)‖+
      ‖phase (2*π*√2*z)-phase (2*π*√2*q)‖)) := by
  rw [compare,compare,mul_assoc (2*π) (√2),←mul_assoc 4]
  exact separated _

end Echo

namespace Law

variable (s : Law)

def echo (u : ℝ) := s.avg fun i =>
  ‖phase (u*s.gap i)-phase (u*s.charge i)‖^2
def axial := s.avg fun i => s.charge i^2

theorem echo_nonneg (u : ℝ) : 0 ≤ s.echo u := s.avg_nonneg fun _ => sq_nonneg _

theorem echo_upper (u : ℝ) : s.echo u ≤ (u^2+4)*s.error := by
  rw [error,←s.avg_mul]
  exact s.avg_mono (fun _ => Echo.upper u _ _)

theorem cs (f g : s.Index → ℝ) :
    (s.avg (fun i => f i*g i))^2 ≤ s.avg (fun i => f i^2)*s.avg (fun i => g i^2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset s.Index)
    (fun i => Real.sqrt (s.weight i)*f i) (fun i => Real.sqrt (s.weight i)*g i)
  have he (i) : Real.sqrt (s.weight i)*f i*(Real.sqrt (s.weight i)*g i) =
      s.weight i*(f i*g i) := by
    rw [mul_mul_mul_comm,←sq,Real.sq_sqrt (s.positive _)]
  simp only [he,mul_pow,Real.sq_sqrt (s.positive _)] at h
  exact h

/-- Squared clipped frequency error controlled by two fixed delays
and a second-moment bound. The estimate holds in each finite system. -/
theorem two_echo :
    s.error^2 ≤ 128*(s.mass+s.total+s.axial)*(s.echo (2*π)+s.echo (2*π*√2)) := by
  let f (i : s.Index) := 1+|s.gap i-s.charge i|
  let g (i : s.Index) := ‖phase (2*π*s.gap i)-phase (2*π*s.charge i)‖+
      ‖phase (2*π*√2*s.gap i)-phase (2*π*√2*s.charge i)‖
  have hh : s.error ≤ 4*s.avg (fun i => f i*g i) := by
    rw [←s.avg_mul]
    exact s.avg_mono fun _ => Echo.lower _ _
  have hf : s.avg (fun i => f i^2) ≤ 4*(s.mass+s.total+s.axial) := by
    rw [mass,total,axial,←avg_add,←avg_add,←avg_mul]
    apply s.avg_mono
    intro i
    unfold f
    nlinarith [sq_abs (s.gap i-s.charge i),sq_nonneg (s.gap i+s.charge i),
      sq_nonneg (|s.gap i-s.charge i|-1)]
  have hg : s.avg (fun i => g i^2) ≤ 2*(s.echo (2*π)+s.echo (2*π*√2)) := by
    rw [echo,echo,←avg_add,←avg_mul]
    apply s.avg_mono
    intro i
    exact (show ∀ a b : ℝ, (a+b)^2 ≤ 2*(a^2+b^2) from by
      intro a b; nlinarith [sq_nonneg (a-b)]) _ _
  have hn := s.avg_nonneg (f:=fun i => f i^2) (fun _ => sq_nonneg _)
  have hn' := s.avg_nonneg (f:=fun i => g i^2) (fun _ => sq_nonneg _)
  apply (pow_le_pow_left₀ s.error_nonneg hh 2).trans
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left ((s.cs f g).trans (mul_le_mul hf hg hn' (hn.trans hf)))
    (sq_nonneg _)).trans_eq (by ring)

end Law

end Squeezing.RotationSpectrum
