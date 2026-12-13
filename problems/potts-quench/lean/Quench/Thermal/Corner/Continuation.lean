module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Quench.Thermal.Corner.Kernel
public import Quench.Thermal.Corner.Angles
public import Quench.Thermal.Crossing.Front
public import Quench.Thermal.Levels

/-!
# Rotating a spacelike trace at angular separation π
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Thermal.Corner

open Complex Metric MeasureTheory
open scoped Real
open Potts.HarmonicBox

variable {δ ε s p u R c y : ℝ} {z : ℂ} {K : ℂ → ℂ} {H : ℝ → ℝ}

open Quench.Tower

variable {τ : Measure Transfer} {o : Offsets} {F : ℕ → ℝ → ℂ → ℂ} {b t : ℝ}

/-- Total heat mass of the transfer spectrum. -/
def total (τ : Measure Transfer) (y : ℝ) := ∫ p, transferHeat y p ∂τ

def turn (z : ℂ) := (π:ℂ)*I - z*I

theorem turn_re (z : ℂ) : (turn z).re = z.im := by simp [turn]

theorem turn_real (x : ℝ) : turn x = ↑(π-x)*I := by
  rw [turn,ofReal_sub,sub_mul]

theorem turn_imaginary (y : ℝ) : turn (y*I) = translate π y := by
  rw [turn,mul_assoc,I_mul_I,mul_neg_one,sub_neg_eq_add,add_comm,translate]

theorem turn_strip {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
    |π-x| + |π-π| < π := by
  rw [sub_self,abs_zero,add_zero,abs_of_nonneg (by linarith [Real.pi_gt_three] : 0 ≤ π-x)]
  linarith

/-- On the upper half-plane we use the spatial representation. Across the
real interval we use the analytic continuation furnished by the traces. -/
def rotated (F : ℕ → ℝ → ℂ → ℂ) (τ : Measure Transfer) (z : ℂ) :=
  if 0 < z.im then spatial τ π (turn z) else extended F π (turn z)

theorem rotated_diff (T : RotatedTraces F (spatial τ)) (h : TransferGrowth τ b)
    (hz : 0 < z.im ∨ (z.im = 0 ∧ 0 < z.re ∧ z.re ≤ 1)) :
    DifferentiableAt ℂ (rotated F τ) z := by
  have ht : DifferentiableAt ℂ turn z := by unfold turn; fun_prop
  rcases hz with hz|⟨he,hx,hx'⟩
  · refine ((h.analytic π (show 0 < (turn z).re by rwa [turn_re])).differentiableAt.comp z ht
      ).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_im.tendsto z).eventually (lt_mem_nhds hz)] with w hw
    exact ite_eq_left hw
  have hr : turn z = ↑(π-z.re)*I := by
    conv_lhs => rw [← re_add_im z,he,ofReal_zero,zero_mul,add_zero]
    exact turn_real _
  have hs := turn_strip hx hx'
  have ht' : DifferentiableAt ℂ (extended F π) (turn z) := hr.symm ▸ T.along_axis hs
  refine (ht'.comp z ht).congr_of_eventuallyEq ?_
  have hh : |(turn z).im| + |π-π| < π := by simpa [hr] using hs
  have hm : (turn z).re < 1 := by simp [turn_re,he]
  have h₁ : Continuous (fun w => |(turn w).im| + |π-π|) := by unfold turn; fun_prop
  have h₂ : Continuous (fun w => (turn w).re) := by unfold turn; fun_prop
  filter_upwards [(h₁.tendsto z).eventually (gt_mem_nhds hh),
    (h₂.tendsto z).eventually (gt_mem_nhds hm)] with w hw hw'
  rw [rotated,Function.comp_apply]
  split_ifs with hp
  · exact (T.agrees hw ⟨by rwa [turn_re],hw'.le⟩).symm
  rfl

def phased (F : ℕ → ℝ → ℂ → ℂ) (τ : Measure Transfer) (t : ℝ) (z : ℂ) :=
  cis (-π*t) * rotated F τ z

theorem data (T : RotatedTraces F (spatial τ)) (h : TransferGrowth τ b)
    (ht : t ∈ Set.Icc (1/2) (3/2)) : Data (phased F τ t) (total τ) := by
  refine ⟨fun _ hz => (rotated_diff T h hz).const_mul _,?_,?_,?_⟩
  · intro x hx hx'
    have hu := T.axis (turn_strip hx hx')
    rw [phased,rotated,ofReal_im,ite_eq_right (lt_irrefl _),turn_real,mul_re,hu.1,mul_zero,
      sub_zero,cis_re,neg_mul,Real.cos_neg]
    have hp := Real.pi_pos
    exact mul_nonpos_of_nonpos_of_nonneg
      (Real.cos_nonpos_of_pi_div_two_le_of_le
        (by nlinarith [ht.1]) (by nlinarith [ht.2])) hu.2
  · intro z hz
    rw [phased,rotated,ite_eq_left hz,norm_mul,cis_norm,one_mul,total,← turn_re z]
    exact h.norm π (by rwa [turn_re])
  intro x y hx hy
  refine integral_mono (h.integrable _ (hx.trans_le hy)) (h.integrable _ hx) fun p => ?_
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hy) p.1.coe_nonneg)

end Quench.Thermal.Corner
end
