module

public import Quench.Pairs.MeasuredPairs
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FunProp

/-!
# The balanced four-colour pair

For collinear positions 0, δ, 1, 1+δ there are six neutral sign
assignments. Four contribute the hyperbolic cosine and the other two
contribute the square-root term. Their connected sum fixes the two
energy powers and the coefficient, independent of lattice amplitudes.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Scales

open Real

namespace Balanced

def root (r : ℝ) : ℝ := √(√(1-r^2))

/-- A charge sum after subtracting the product of the two pairs. -/
def shape (r : ℝ) : ℝ :=
  (cosh (log (1-r^2) / 4) - 1) / √r + √r / (2*root r)

def remainder (r : ℝ) : ℝ :=
  (1 + r^3 / ((1+root r) * (1+root r^2))^2) / (2*root r)

/-- An exact expression without cancellation at zero separation. -/
theorem shape_factor {r : ℝ} (hr : 0 < r) (hs : r < 1) :
    shape r = √r * remainder r := by
  have ha : 0 < 1-r^2 := by nlinarith
  have hp : 0 < root r := by unfold root; positivity
  have hc : exp (log (1-r^2)/4) = root r := by
    rw [show log (1-r^2)/4 = log (1-r^2)/2/2 by ring, exp_half, exp_half, exp_log ha]
    rfl
  have hpow : (root r ^ 2)^2 = 1-r^2 := by
    unfold root
    rw [sq_sqrt (sqrt_nonneg _), sq_sqrt ha.le]
  have H : (1-root r) * ((1+root r) * (1+root r^2)) = r^2 := by
    linear_combination -hpow
  have hd : 1-root r = r^2 / ((1+root r) * (1+root r^2)) :=
    (eq_div_iff (by positivity)).mpr H
  unfold shape remainder
  rw [cosh_eq, exp_neg, hc]
  have hx : (root r + (root r)⁻¹)/2 - 1 = (1-root r)^2 / (2*root r) := by
    field_simp
    ring
  rw [hx, hd]
  have ht : 0 < √r := by positivity
  field_simp
  have hj := sq_sqrt hr.le
  ring_nf
  simp only [hj]
  ring

theorem remainder_at_zero : ContinuousAt remainder 0 ∧ remainder 0 = 1/2 := by
  have h : root 0 = 1 := by simp [root]
  have hr : ContinuousAt root 0 := by unfold root; fun_prop
  refine ⟨?_, by norm_num [remainder,h]⟩
  unfold remainder
  have h₁ : ((1+root 0) * (1+root 0^2))^2 ≠ 0 := by norm_num [h]
  have h₂ : 2*root 0 ≠ 0 := by norm_num [h]
  fun_prop

theorem shape_log :
    Tendsto (fun d ↦ log (shape (exp (-d))) / 2 + (1/4)*d)
          atTop (𝓝 (-(log 2)/2)) := by
  obtain ⟨hc,h⟩ := remainder_at_zero
  have ht : Tendsto (fun d ↦ remainder (exp (-d))) atTop (𝓝 (1/2)) :=
    h ▸ hc.tendsto.comp tendsto_exp_neg_atTop_nhds_zero
  have hu := (ht.log (by norm_num)).div_const 2
  rw [one_div,log_inv] at hu
  apply hu.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ), ht.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with d hd hp
  have hr := exp_pos (-d)
  have hs : exp (-d) < 1 := exp_lt_one_iff.mpr (by linarith)
  rw [shape_factor hr hs, log_mul (by positivity) hp.ne', log_sqrt hr.le, log_exp]
  ring

end Balanced

/-- Four-colour inference in the original covariance normalization. -/
theorem Measurements.four_colours (M : Measurements) (hx : M.x = 1/8)
    (H : ∀ᶠ d in atTop, M.shape d = Balanced.shape (exp (-d))) :
    Ratios M.bond (-(1/2)) ∧ Ratios M.coeff (1/4) ∧
    Tendsto (fun s ↦ M.coeff s * M.bond s / M.spin s) atTop (𝓝 (1/√2)) := by
  have hp := M.logs.four_colours hx (Balanced.shape_log.congr' (by
    filter_upwards [H] with d hd
    simp only [Measurements.logs,hd]))
  refine ⟨(ratios_iff (Eventually.of_forall M.bond_pos)).mpr hp.1,
    (ratios_iff (Eventually.of_forall M.coeff_pos)).mpr hp.2.2,?_⟩
  have ha := M.strength hp.2.1
  rw [neg_div, exp_neg,exp_half,exp_log (by norm_num : (0:ℝ) < 2), ← one_div] at ha
  exact ha

end Quench.Scales
end
