module

public import Kpz.Profile.WaveSchurIntegral
public import Kpz.Profile.WaveSchurReadout

/-!
# Matching the shrinking rectangle to the discrete grid
-/

@[expose] public section

noncomputable section

open Real Set Filter
open scoped Topology

namespace Kpz.Profile.Schur.Rectangle

open UniformColour.Certificate UniformColour.Certificate.Square

variable {x u : ℝ}


abbrev Steps := Set.Ioc (0:ℝ) (1/10^8)

def toward : Filter Steps := comap Subtype.val (𝓝[>] (0:ℝ))

lemma step_range : Set.range (@Subtype.val ℝ (· ∈ Steps)) ∈ 𝓝[>] (0:ℝ) := by
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ)<1/10^8)] with u hu
  exact ⟨⟨u,hu⟩,rfl⟩

instance : NeBot toward :=
  comap_neBot_iff_frequently.mpr (Filter.Eventually.frequently step_range)

lemma shrinking : Tendsto (fun v : Steps => (v:ℝ)) toward (𝓝 0) :=
  tendsto_comap.mono_right nhdsWithin_le_nhds

variable (hx : x ∈ Icc (0:ℝ) 1.8)

include hx in
lemma valid (v : Steps) : Geometry (v:ℝ) x :=
  ⟨hx.1,by linarith only [hx.2],v.property.1,v.property.2⟩

lemma step_scale (h : Geometry u x) : side u x * step u x ^ 3 = 1 := by
  rw [step,← rpow_mul_natCast h.side_positive.le]
  norm_num [rpow_neg_one,h.side_positive.ne']

def grid (v : Steps) : Mesh where
  h := step v x
  L := side v x
  pos := (valid hx v).positive.trans_le (valid hx v).step_bounds.1
  small := (valid hx v).step_bounds.2.trans (by linarith only [v.property.2])
  balance := step_scale (valid hx v)

lemma ratio_eq (h : Geometry u x) :
    (u / step u x)^6 = 1 - (x*u/2)^2 := by
  have hu := h.positive
  have hp := hu.trans_le h.step_bounds.1
  have hl : side u x^2 = Clock.left u x * Clock.right u x :=
    sq_sqrt (mul_nonneg (h.lengths.1.trans_le h.lengths.2).le h.lengths.1.le)
  have ht : (u / step u x)^3 = u^3 * side u x := by
    rw [div_pow,div_eq_iff (by positivity),mul_assoc,step_scale h,mul_one]
  rw [show (6:ℕ)=3*2 by decide,pow_mul,ht,mul_pow,hl,Clock.left,Clock.right]
  field_simp
  ring

include hx

lemma ratio : Tendsto (fun v : Steps => (v:ℝ) / step v x) toward (𝓝 1) := by
  have he := (((shrinking.const_mul x).div_const 2).pow 2).const_sub 1
  norm_num at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' he tendsto_const_nhds ?_ ?_
  · refine .of_forall fun v => ?_
    have hv := valid hx v
    have hp := hv.positive
    have ht := hp.trans_le hv.step_bounds.1
    rw [← ratio_eq hv]
    exact pow_le_of_le_one (by positivity) ((div_le_one ht).mpr hv.step_bounds.1) (by decide)
  exact .of_forall (fun v => (div_le_one (grid hx v).pos).mpr (valid hx v).step_bounds.1)

lemma step_limit : Tendsto (fun v : Steps => step v x) toward (𝓝 0) := by
  have hu := shrinking.const_mul 2
  rw [mul_zero] at hu
  exact squeeze_zero (fun v => (grid hx v).pos.le) (fun v => (valid hx v).step_bounds.2) hu

lemma offset (v : Steps) : 0 ≤ log (scale v x) :=
  log_nonneg (valid hx v).scale_bounds.1

end Kpz.Profile.Schur.Rectangle
