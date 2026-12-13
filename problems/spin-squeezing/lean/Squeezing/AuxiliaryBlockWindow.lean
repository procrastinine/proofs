module

public import Squeezing.AuxiliaryBlockAngular

@[expose] public section

/-!
# Convergence of the conditional angular response

The limiting magnetization of a multiplet is the classical Langevin
response. The estimate is uniform over all sectors close to a fixed
positive radius and over a converging sequence of field strengths.
-/

noncomputable section
namespace Squeezing.AuxiliaryBlock

open Layer.Thermal Filter
open scoped Topology

variable {w r h : ℝ} {W : ℕ → ℝ}

theorem tanh_lt (hx : 0 < w) : Real.tanh w < w := by
  have hs : Layer.Thermal.slope (w/2) ≤ 1 := by
    apply ge_of_tendsto slope_at_zero
    have h₁ : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
    have h₂ : ∀ᶠ x in 𝓝[>] (0:ℝ), x < w/2 :=
      (eventually_lt_nhds (half_pos hx)).filter_mono nhdsWithin_le_nhds
    filter_upwards [h₁,h₂] with x h₁' h₂'
    exact (slope_decreasing h₁' (half_pos hx) h₂').le
  have ht := (slope_decreasing (half_pos hx) hx (half_lt_self hx)).trans_le hs
  rwa [Layer.Thermal.slope,div_lt_iff₀ hx,one_mul] at ht

theorem response_pos (hw : 0 < w) (hr : 0 < r) : 0 < response w r := by
  have hp : 0 < Real.tanh (w*r) := by
    simpa using! tanh_increasing (show 0 < w*r by positivity)
  rw [response_eq,sub_pos,div_lt_div_iff₀ hw hp,one_mul,mul_comm r]
  exact tanh_lt (by positivity)

theorem response_lt (hw : 0 < w) (hr : 0 < r) : response w r < r := by
  have he := Real.add_one_lt_exp (show 2*(w*r) ≠ 0 by positivity)
  have h : 0 < Real.exp (w*r)-Real.exp (-(w*r)) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (neg_lt_self (mul_pos hw hr)))
  rw [response,endpoints,add_zero,sub_lt_iff_lt_add,div_lt_iff₀ h]
  have hb := mul_lt_mul_of_pos_right he (Real.exp_pos (-(w*r)))
  rw [←Real.exp_add,show 2*(w*r)+-(w*r)=w*r by ring] at hb
  field_simp
  rw [mul_comm w r] at hb
  linarith

theorem offset_bounds (hw : 0 < w) (hh : 0 < h) :
    1/w ≤ offset w h ∧ offset w h ≤ Real.exp (w*h)/w := by
  have ht : 0 < Real.exp (w*h)-1 := sub_pos.mpr
    (Real.one_lt_exp_iff.mpr (by positivity))
  rw [offset,div_le_div_iff₀ hw ht,div_le_div_iff₀ ht hw]
  constructor
  · have hp := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(w*h)))
      (Real.exp_pos (w*h)).le
    rw [←Real.exp_add,neg_add_cancel,Real.exp_zero] at hp
    linarith
  · linear_combination Real.exp (w*h) * Real.add_one_le_exp (w*h)

theorem offset_limit (hw : 0 < w) (hW : Tendsto W atTop (𝓝 w)) :
    Tendsto (fun n => offset (W n) (1/volume n)) atTop (𝓝 (1/w)) := by
  have hl := (tendsto_const_nhds (x:=(1:ℝ))).div hW hw.ne'
  have hu := (hW.mul inv_volume).rexp.div hW hw.ne'
  rw [mul_zero,Real.exp_zero] at hu
  have hp := hW.eventually (eventually_gt_nhds hw)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [hp,volume_large] with n hw' hn
    exact (offset_bounds hw' (one_div_pos.mpr (volume_pos hn))).1
  filter_upwards [hp,volume_large] with n hw' hn
  exact (offset_bounds hw' (one_div_pos.mpr (volume_pos hn))).2

theorem endpoints_continuous (hw : 0 < w) (hr : 0 < r) :
    ContinuousAt (fun x : ℝ × ℝ × ℝ => endpoints x.1 x.2.1 x.2.2) (w,r,0) := by
  have h : 0 < Real.exp (w*(r+0))-Real.exp (-(w*r)) := by
    rw [add_zero]
    exact sub_pos.mpr (Real.exp_lt_exp.mpr (neg_lt_self (mul_pos hw hr)))
  unfold endpoints
  exact ContinuousAt.div (by fun_prop) (by fun_prop) h.ne'

theorem angular_uniform (hw : 0 < w) (hr : 0 < r) (hW : Tendsto W atTop (𝓝 w))
    (ε : ℝ) (he : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ j ∈ Finset.range (n+1), |radius n j-r| < δ →
      |angular n j (W n)-response w r| ≤ ε := by
  obtain ⟨δ,hδ,hf⟩ := Metric.continuousAt_iff.mp (endpoints_continuous hw hr) _ (half_pos he)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [volume_large,hW.eventually (eventually_gt_nhds hw),
    Metric.tendsto_nhds.mp hW _ hδ,Metric.tendsto_nhds.mp inv_volume _ hδ,
    Metric.tendsto_nhds.mp (offset_limit hw hW) _ (half_pos he)] with n hn hw' ha hb hc j _ hj
  have ht := hf (x:=(W n,radius n j,1/volume n)) (by
    rw [Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff]
    exact ⟨ha,by rwa [Real.dist_eq],hb⟩)
  change dist (endpoints (W n) (radius n j) (1/volume n)) (endpoints w r 0) < ε/2 at ht
  rw [Real.dist_eq,abs_lt] at ht hc
  rw [angular_formula hn j hw',response,abs_le]
  constructor <;> linarith

end Squeezing.AuxiliaryBlock
