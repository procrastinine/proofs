module

public import Kpz.Profile.WaveSquareFourierMoment
public import Mathlib.Analysis.Calculus.Deriv.ZPow

/-!
# Moving a Fourier coefficient to a concentric circle

For functions holomorphic off zero, Cauchy's theorem lets the radius of
the averaging circle vary. The inner radius controls positive indices in
the kernel convention, and the outer radius controls negative indices.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Real Set
open scoped ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Circle

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

lemma mode_zpow (j : ℤ) (x : Point) : mode j x = (mode 1 x)^j := by
  rcases le_total 0 j with hj|hj
  · lift j to ℕ using hj
    rw [zpow_natCast,mode_pow]
  have h : (j.natAbs:ℤ) = -j := by omega
  have he : mode j x = (mode (j.natAbs:ℤ) x)⁻¹ := by
    rw [h,← inv_mode]
    exact (show mode (-j) x = conj (mode j x) from fourier_neg).symm ▸ by simp
  rw [he,mode_pow,← zpow_natCast,h,zpow_neg,inv_inv]

private lemma move_average {g : ℂ → ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hd : ∀ z, z ≠ 0 → DifferentiableAt ℂ g z) :
    circleAverage g 0 R = circleAverage g 0 r := by
  have hc : ContinuousOn g (closedBall (0:ℂ) R \ ball 0 r) := by
    intro z hz
    exact (hd z (fun h => hz.2 (h.symm ▸ mem_ball_self hr))).continuousAt.continuousWithinAt
  rw [circleAverage_eq_circleIntegral (hr.trans_le hrR).ne',circleAverage_eq_circleIntegral hr.ne']
  congr 1
  refine Complex.circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable
    hr hrR countable_empty hc ?_
  intro z hz
  exact hd z fun h => hz.1.2 (h.symm ▸ mem_closedBall_self hr.le)

lemma shifted_average {g : ℂ → ℂ} {r C : ℝ} (j : ℤ) (hr : 0 < r)
    (hd : ∀ z, z ≠ 0 → DifferentiableAt ℂ g z)
    (hg : ∀ z, ‖z‖=r → ‖g z‖ ≤ C) :
    ‖∫ x, g (mode 1 x) * mode j x ∂law‖ ≤ C*r^j := by
  let f (z : ℂ) := g z * z^j
  have hf (z : ℂ) (h : z ≠ 0) : DifferentiableAt ℂ f z :=
    (hd z h).mul (differentiableAt_zpow.mpr (.inl h))
  have he : circleAverage f 0 1 = circleAverage f 0 r := by
    rcases le_total r 1 with h|h
    · exact move_average hr h hf
    exact (move_average zero_lt_one h hf).symm
  simp_rw [mode_zpow j]
  rw [average_mode f,he]
  refine norm_circleAverage_le_circleAverage_norm.trans
    (circleAverage_mono_on_of_le_circle (ContinuousOn.circleIntegrable' ?_) ?_)
  · intro z hz
    rw [mem_sphere,dist_zero_right,abs_of_pos hr] at hz
    exact (hf z (norm_pos_iff.mp (hz.symm ▸ hr))).continuousAt.norm.continuousWithinAt
  intro z hz
  rw [mem_sphere,dist_zero_right,abs_of_pos hr] at hz
  unfold f
  rw [norm_mul,norm_zpow,hz]
  exact mul_le_mul_of_nonneg_right (hg z hz) (by positivity)

theorem weighted_average {g : ℂ → ℂ} {C : ℝ} (hc : 0 ≤ C)
    (hd : ∀ z, z ≠ 0 → DifferentiableAt ℂ g z)
    (hg : ∀ z, ‖z‖=4/5 ∨ ‖z‖=5/4 → ‖g z‖ ≤ C) (j : ℤ) :
    ‖∫ x, g (mode 1 x) * mode j x ∂law‖ ≤ C*(0.95:ℝ)^(4*j.natAbs) := by
  rw [pow_mul]
  rcases le_total 0 j with hj|hj
  · refine (shifted_average j (show (0:ℝ)<4/5 by norm_num) hd
      (fun z hz => hg z (.inl hz))).trans ?_
    rw [show (4/5:ℝ)^j = (4/5:ℝ)^j.natAbs from by
      rw [← zpow_natCast,show (j.natAbs:ℤ) = j by omega]]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) hc
  refine (shifted_average j (show (0:ℝ)<5/4 by norm_num) hd
    (fun z hz => hg z (.inr hz))).trans ?_
  have hj' : (5/4:ℝ)^j = (4/5:ℝ)^j.natAbs := by
    rw [show (4/5:ℝ) = (5/4:ℝ)⁻¹ by norm_num,inv_pow,← zpow_natCast,
      show (j.natAbs:ℤ) = -j by omega,zpow_neg,inv_inv]
  rw [hj']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) hc

end Kpz.Profile.UniformColour.Certificate.Square.Circle
