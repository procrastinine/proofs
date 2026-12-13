module

public import Quench.Thermal.Branch

/-!
# The normalized transfer amplitude

The half-turn phase cancels against the branch of the inverse kernel.
Reflection then gives the same shift law in both half-planes. The power
bound at small real separation becomes the precise off-axis estimate
needed at the two exceptional heights.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex Metric
open scoped Real

namespace Quench.Thermal

structure TransferData (V : ℝ → ℂ → ℂ) (x b : ℝ) : Prop where
  analytic : ∀ θ z, 0 < z.re → AnalyticAt ℂ (V θ) z
  period : ∀ θ z, 0 < z.re → V (θ+2*π) z = V θ z
  phase : ∀ θ z, 0 < z.re →
    V θ (translate π z) = exp (-(↑x*(π*I))) * V (θ+π) z
  power : ∃ C : ℝ, 0 ≤ C ∧ ∀ θ z, 0 < z.re → z.re ≤ 1 → ‖V θ z‖ * z.re ^ b ≤ C
  decay : ∃ M : ℝ, 0 ≤ M ∧ ∀ θ z, 1 ≤ z.re → ‖V θ z‖ * Real.exp (x*z.re) ≤ M

def ratio (V : ℝ → ℂ → ℂ) (x θ : ℝ) (z : ℂ) :=
  V θ z * inverseBranch x θ z

def reflectRight (z : ℂ) := if 0 < z.re then z else -z

def radial (V : ℝ → ℂ → ℂ) (x θ : ℝ) (z : ℂ) := ratio V x θ (reflectRight z)

variable {V : ℝ → ℂ → ℂ} {x b : ℝ} {z c : ℂ}

theorem reflectRight_re (z : ℂ) : (reflectRight z).re = |z.re| := by
  unfold reflectRight
  split_ifs with h
  · exact (abs_of_pos h).symm
  · exact (abs_of_nonpos (not_lt.mp h)).symm

theorem reflectRight_pos (hz : z ∈ offAxis) : 0 < (reflectRight z).re := by
  rw [reflectRight_re]
  exact abs_pos.mpr hz

theorem reflectRight_analytic (hz : z ∈ offAxis) : AnalyticAt ℂ reflectRight z := by
  rcases lt_or_gt_of_ne (show z.re ≠ 0 from hz) with h|h
  · refine (show AnalyticAt ℂ (fun w : ℂ => -w) z by fun_prop).congr ?_
    filter_upwards [(continuous_re.tendsto z).eventually (gt_mem_nhds h)] with w hw
    exact (ite_eq_right hw.not_gt).symm
  · refine (show AnalyticAt ℂ (fun w : ℂ => w) z by fun_prop).congr ?_
    filter_upwards [(continuous_re.tendsto z).eventually (lt_mem_nhds h)] with w hw
    exact (ite_eq_left hw).symm

theorem TransferData.ratio_analytic (h : TransferData V x b) (θ : ℝ) (hz : 0 < z.re) :
    AnalyticAt ℂ (ratio V x θ) z := (h.analytic θ z hz).mul (inverseBranch_analytic x θ hz)

theorem TransferData.analytic_radial (h : TransferData V x b) (θ : ℝ) (z : ℂ) (hz : z ∈ offAxis) :
    AnalyticAt ℂ (radial V x θ) z :=
  (h.ratio_analytic θ (reflectRight_pos hz)).comp (reflectRight_analytic hz)

theorem TransferData.ratio_period (h : TransferData V x b) (θ : ℝ) (hz : 0 < z.re) :
    ratio V x (θ+π+π) z = ratio V x θ z := by
  have hp : V (θ+π+π) z = V θ z := by rw [add_assoc,← two_mul,h.period θ z hz]
  simp only [ratio,hp,inverseBranch,reduced,denominator,ofReal_add,cos_add_pi,neg_neg]

theorem TransferData.ratio_phase (h : TransferData V x b) (θ : ℝ) (hz : 0 < z.re) :
    ratio V x θ (translate π z) = ratio V x (θ+π) z := by
  rw [ratio,ratio,h.phase θ z hz,inverseBranch_shift,Complex.exp_neg]
  have hn := Complex.exp_ne_zero ((x:ℂ)*(π*I))
  field_simp

theorem TransferData.radial_phase (h : TransferData V x b) (θ : ℝ) (hz : z ∈ offAxis) :
    radial V x θ (translate π z) = radial V x (θ+π) z := by
  simp only [radial,reflectRight,translate_re]
  rcases lt_or_gt_of_ne (show z.re ≠ 0 from hz) with hn|hn
  · simp only [ite_eq_right hn.not_gt]
    have hp : 0 < (-(translate π z)).re := by rw [neg_re,translate_re];exact neg_pos.mpr hn
    have he : translate π (-(translate π z)) = -z := by unfold translate;ring
    rw [← h.ratio_period θ hp,← h.ratio_phase (θ+π) hp,he]
  · simp only [ite_eq_left hn,h.ratio_phase θ hn]

theorem TransferData.periodic_radial (h : TransferData V x b) (θ : ℝ) (hz : z ∈ offAxis) :
    radial V x θ (translate (2*π) z) = radial V x θ z := by
  rw [two_mul,← translate_add,h.radial_phase θ (translate_mem _ hz),h.radial_phase (θ+π) hz]
  exact h.ratio_period θ (reflectRight_pos hz)

theorem TransferData.edge_estimate (h : TransferData V x b) (hx : 0 < x)
    {θ : ℝ} (hc : c.re = 0) (hi : |c.im| = θ) :
    AxisBound (radial V x θ) c x b := by
  obtain ⟨C,hC,hp⟩ := h.power
  obtain ⟨A,hA,hb⟩ := denominator_lipschitz hc hi
  have he : ∀ᶠ w in 𝓝 c, |w.re| < 1 :=
    (continuous_re.abs.tendsto c).eventually (gt_mem_nhds (by simp [hc]))
  refine ⟨C*A^x,by positivity,?_⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,hb.filter_mono nhdsWithin_le_nhds]
    with w hw h₁
  intro hn
  have hf : denominator θ (reflectRight w) = denominator θ w := by
    unfold reflectRight
    split_ifs
    · rfl
    · exact denominator_even θ w
  have hs := hp θ (reflectRight w) (reflectRight_pos hn) (by rw [reflectRight_re];exact hw.le)
  rw [reflectRight_re] at hs
  rw [radial,ratio,norm_mul,inverseBranch_norm,hf,mul_right_comm,mul_assoc C,
    ← Real.mul_rpow hA.le dist_nonneg]
  exact mul_le_mul hs (Real.rpow_le_rpow (norm_nonneg _) h₁ hx.le) (by positivity) hC

theorem TransferData.ends (h : TransferData V x b) (hx : 0 < x) (θ : ℝ) :
    ∃ R M : ℝ, ∀ z ∈ offAxis, R ≤ |z.re| → ‖radial V x θ z‖ ≤ M := by
  obtain ⟨M,hM,hm⟩ := h.decay
  refine ⟨1,M*4^x,fun z hz hr => ?_⟩
  have hp := reflectRight_pos hz
  have he := hm θ (reflectRight z) (by rw [reflectRight_re];exact hr)
  rw [radial,ratio,norm_mul,inverseBranch,norm_mul,norm_exp,norm_cpow_real,mul_re,ofReal_re,
    ofReal_im,zero_mul,sub_zero,← mul_assoc]
  exact mul_le_mul he (Real.rpow_le_rpow (norm_nonneg _) (reduced_norm θ hp.le) hx.le)
    (by positivity) hM

end Quench.Thermal
end
