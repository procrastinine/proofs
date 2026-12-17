module

public import Kpz.ThermalHierarchy.WeakMixing

/-!
# The location of the small positive crossing

The conclusion combines existence and uniqueness for all sufficiently
small positive couplings with the first-order asymptotic of the root.
-/

@[expose] public section
noncomputable section
open Set Filter Topology

namespace Kpz.ThermalHierarchy.CutPotential

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  {M : E → ℝ} {C ρ A : ℝ} {e c : E}


/-- The zero of the overlap on a direction where a zero exists.
Only the values in the existence interval are used. -/
def crossing (M : E → ℝ) (C : ℝ) (x : E) := Function.invFun (overlap M C x) 0

variable (h : CutPotential M) (hC : 0 < C) (hρ : 0 < ρ) (hA : 0 < A)
    (h₀ : ∀ s : ℝ, overlap M C (s • e + c) 0 = ρ * s)
    (h₁ : deriv (overlap M C c) 0 = -A)

include hρ h₀ in
private lemma mixing_ne {s : ℝ} (hs : 0 < s) : s • e + c ≠ 0 := by
  intro he
  have hz := h₀ s
  rw [he,overlap_zero] at hz
  simp only [smul_zero,deriv_const',mul_zero] at hz
  exact (mul_pos hρ hs).ne hz

include h hC hρ hA h₀ h₁

theorem crossing_exists :
    ∀ᶠ s : ℝ in 𝓝[>] 0,
      0 < crossing M C (s • e + c) ∧
      deriv (overlap M C (s • e + c)) (crossing M C (s • e + c)) < 0 ∧
      ∀ t, overlap M C (s • e + c) t = 0 ↔ t = crossing M C (s • e + c) := by
  let t := ρ/A+1
  have hp : 0 < t := by unfold t; positivity
  have he : ρ - A*t < 0 := by
    unfold t
    rw [mul_add,mul_div_cancel₀ _ hA.ne']
    linarith
  have ht := (tendsto_order.mp (h.mixing_limit hC h₀ h₁ hp)).2 0 he
  filter_upwards [self_mem_nhdsWithin, ht] with s hs hr
  have hs' : 0 < s := hs
  have hf := (div_lt_iff₀ hs').mp hr
  rw [zero_mul] at hf
  have hg := h.overlap_analytic C (s • e + c)
  have hi : 0 < overlap M C (s • e + c) 0 := (h₀ s).symm ▸ mul_pos hρ hs'
  obtain ⟨r,-,hz⟩ := intermediate_value_Icc' (mul_pos hp hs').le
    (hg.continuousOn.mono (subset_univ _)) (show 0 ∈ Icc _ _ from ⟨hf.le,hi.le⟩)
  have hh := h.cancellation hC (mixing_ne hρ h₀ hs') (Function.invFun_eq ⟨r,hz⟩)
  exact ⟨hh.2.2.1.mpr hi,hh.1,hh.2.1⟩

theorem crossing_slope :
    Tendsto (fun s : ℝ => crossing M C (s • e + c)/s) (𝓝[>] 0) (𝓝 (ρ/A)) := by
  have hr := h.crossing_exists hC hρ hA h₀ h₁
  have hp := div_pos hρ hA
  rw [tendsto_order]
  constructor
  · intro t ht
    by_cases hs : 0 < t
    · have hh : 0 < ρ - A*t := sub_pos.mpr ((mul_comm A t).trans_lt ((lt_div_iff₀ hA).mp ht))
      have he := (tendsto_order.mp (h.mixing_limit hC h₀ h₁ hs)).1 0 hh
      filter_upwards [self_mem_nhdsWithin,hr,he] with s hs' hb hv
      have hs₀ : 0 < s := hs'
      have hpos := (lt_div_iff₀ hs₀).mp hv
      rw [zero_mul,← (hb.2.2 _).mpr rfl] at hpos
      exact (lt_div_iff₀ hs₀).mpr ((h.overlap_strictAnti hC (mixing_ne hρ h₀ hs₀)).lt_iff_gt.mp hpos)
    · filter_upwards [self_mem_nhdsWithin,hr] with s hs' hb
      exact lt_of_le_of_lt (not_lt.mp hs) (div_pos hb.1 hs')
  · intro t ht
    have hh : ρ - A*t < 0 := sub_neg.mpr (((div_lt_iff₀ hA).mp ht).trans_eq (mul_comm t A))
    have he := (tendsto_order.mp (h.mixing_limit hC h₀ h₁ (hp.trans ht))).2 0 hh
    filter_upwards [self_mem_nhdsWithin,hr,he] with s hs hb hv
    have hs₀ : 0 < s := hs
    have hneg := (div_lt_iff₀ hs₀).mp hv
    rw [zero_mul,← (hb.2.2 _).mpr rfl] at hneg
    exact (div_lt_iff₀ hs₀).mpr ((h.overlap_strictAnti hC (mixing_ne hρ h₀ hs₀)).lt_iff_gt.mp hneg)

end Kpz.ThermalHierarchy.CutPotential
