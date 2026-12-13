module

public import Quench.Three.Dilation.Factors
public import Quench.Three.Dilation.Limit

/-!
# Comparing the zero and charged amplitudes across circumferences
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Magnetic.Dilation

open scoped Real


open Complex

variable {v c : ℂ → ℂ}

theorem regular_part (h : Controlled v)
    (he : shifts [0,2,-16/15,4/15,16/15,2,2,-6/5,4/5] v = 0) :
    ∃ A B C : ℂ, ∀ z : ℂ, v z =
      A + B * exp (↑(4/15:ℝ)*z) + C * exp (↑(4/5:ℝ)*z) := by
  have h' := h.filter [0,2,-16/15,4/15,16/15,2,2,-6/5,4/5] (by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro b (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> norm_num) he
  have hh : shifts [0,4/15,4/5] v = 0 := by
    convert h' using 2
    norm_num [List.filter]
  change shift 0 (shift (4/15) (shift (4/5) v)) = 0 at hh
  obtain ⟨D,E,hd⟩ := (h.next (4/5)).two (by norm_num) (by norm_num) (by norm_num) hh
  rw [shift_comm (4/15) (4/5)] at hh
  obtain ⟨F,G,hf⟩ := (h.next (4/15)).two (by norm_num) (by norm_num) (by norm_num) hh
  let d := phase (4/15)-phase (4/5)
  refine ⟨(D-F)/d,E/d, -G/d,fun z => ?_⟩
  refine (reconstruct (a := 4/15) (b := 4/5)
    (phase_ne (by norm_num) (by norm_num) (by norm_num)) v z).trans ?_
  rw [hd,hf,Complex.ofReal_zero,zero_mul,Complex.exp_zero]
  unfold d
  ring

theorem charged_part (h : Controlled c)
    (he : shifts [0,2,-4/15,-16/15,16/15,2,6/5,2,-4/5] c = 0) :
    ∃ A B : ℂ, ∀ z : ℂ, c z = A + B * exp (↑(-4/15:ℝ)*z) := by
  have h' := h.filter [0,2,-4/15,-16/15,16/15,2,6/5,2,-4/5] (by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro b (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> norm_num) he
  have hh : shifts [0,-4/15] c = 0 := by
    convert h' using 2
    norm_num [List.filter]
  change shift 0 (shift (-4/15) c) = 0 at hh
  obtain ⟨A,B,hc⟩ := h.two (by norm_num) (by norm_num) (by norm_num) hh
  exact ⟨A,B,fun z => by simpa only [ofReal_zero,zero_mul,Complex.exp_zero,mul_one] using hc z⟩

theorem mode_zero {b : ℝ} (hb : b < 0) (A : ℂ) :
    Tendsto (fun r : ℝ => A * exp (b*↑r)) atTop (𝓝 0) := by
  have h := (continuous_ofReal.tendsto 0).comp
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hb))
  simpa only [Function.comp_def,ofReal_exp,ofReal_mul,id_eq,ofReal_zero,mul_zero] using h.const_mul A

theorem compared_zero {b : ℝ} {A : ℂ} (hb : 0 < b)
    (hr : ∀ r : ℝ, ‖v r‖ ≤ ‖c r‖) (hc : Tendsto (fun r : ℝ => c r) atTop (𝓝 A)) :
    Tendsto (fun r : ℝ => v r * exp (↑(-b)*↑r)) atTop (𝓝 0) := by
  have h := mode_zero (neg_lt_zero.mpr hb) 1
  simp only [one_mul] at h
  have hh := hc.norm.mul h.norm
  rw [norm_zero,mul_zero] at hh
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun r => ?_) hh
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hr r) (norm_nonneg _)


/-- Of the permitted dilation modes in the two sectors, only the
constant can contribute to a vacuum term dominated by the charged term. -/
theorem rigid (hv : Differentiable ℂ v) (hc : Differentiable ℂ c)
    (gv : Growth v) (gc : Growth c)
    (hv₀ : shifts [0,2,-16/15,4/15,16/15,2,2,-6/5,4/5] v = 0)
    (hc₀ : shifts [0,2,-4/15,-16/15,16/15,2,6/5,2,-4/5] c = 0)
    (hr : ∀ r : ℝ, ‖v r‖ ≤ ‖c r‖) (z : ℂ) : v z = v 0 := by
  obtain ⟨D,E,hc'⟩ := charged_part ⟨hc,gc⟩ hc₀
  have ht : Tendsto (fun r : ℝ => c r) atTop (𝓝 D) := by
    have h := (mode_zero (by norm_num : (-4/15:ℝ) < 0) E).const_add D
    rw [add_zero] at h
    exact h.congr fun r => (hc' r).symm
  obtain ⟨A,B,C,hv'⟩ := regular_part ⟨hv,gv⟩ hv₀
  have hC : C = 0 := by
    have h := ((mode_zero (by norm_num : -(4/5:ℝ) < 0) A).add
      (mode_zero (by norm_num : (4/15:ℝ)-4/5 < 0) B)).add_const C
    rw [zero_add,zero_add] at h
    refine tendsto_nhds_unique (h.congr ?_) (compared_zero (by norm_num : (0:ℝ) < 4/5) hr ht)
    intro r
    rw [hv',add_mul,add_mul,mul_assoc B,mul_assoc C,← Complex.exp_add,← Complex.exp_add,
      ofReal_neg,ofReal_sub,sub_mul,neg_mul,add_neg_cancel,exp_zero,mul_one,sub_eq_add_neg]
  have hB : B = 0 := by
    have h := (mode_zero (by norm_num : -(4/15:ℝ) < 0) A).add_const B
    rw [zero_add] at h
    refine tendsto_nhds_unique (h.congr ?_) (compared_zero (by norm_num : (0:ℝ) < 4/15) hr ht)
    intro r
    rw [hv',hC,zero_mul,add_zero,add_mul,mul_assoc B,← Complex.exp_add,ofReal_neg,neg_mul,
      add_neg_cancel,exp_zero,mul_one]
  rw [hv' z,hv' 0,hC,hB]
  ring

theorem real_rigid {g f : ℝ → ℂ} (hg : RealGrowth g) (hf : RealGrowth f)
    (hv₀ : ∀ n, shifts [0,2,-16/15,4/15,16/15,2,2,-6/5,4/5] (smooth n g) = 0)
    (hc₀ : ∀ n, shifts [0,2,-4/15,-16/15,16/15,2,6/5,2,-4/5] (smooth n f) = 0)
    (hr : ∀ t : ℝ, g t = ↑(g t).re ∧ f t = ↑(f t).re ∧ 0 ≤ (g t).re ∧ (g t).re ≤ (f t).re)
    (r : ℝ) : g r = g 0 := by
  refine tendsto_nhds_unique ((hg.smooth_limit r).congr ?_) (hg.smooth_limit 0)
  intro n
  rw [ofReal_zero]
  exact rigid (hg.smooth_diff n) (hf.smooth_diff n) (hg.smooth_growth n) (hf.smooth_growth n)
    (hv₀ n) (hc₀ n) (hg.smooth_mono hf hr n) r
end Quench.Potts.Three.Magnetic.Dilation
end
