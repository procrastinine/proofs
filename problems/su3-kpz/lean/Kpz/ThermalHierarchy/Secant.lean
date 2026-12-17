module

public import Kpz.ThermalHierarchy.Potential

/-!
# Uniqueness and simplicity of a thermal cancellation

The signed static overlap is a multiple of a secant slope. At infinite
temperature we take the derivative, so this is an analytic function on
the whole real axis. Its derivative is strictly negative even when the
Hessian of the cut potential is only semidefinite away from the trace.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace Kpz.ThermalHierarchy

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The signed current overlap of us:eq:overlap, including its value at
zero. Here C denotes the adjoint Casimir. -/
def overlap (M : E → ℝ) (C : ℝ) (d : E) (β : ℝ) :=
  -C * dslope (fun t : ℝ => M (t • d)) 0 β

@[simp]
theorem overlap_zero (M : E → ℝ) (C : ℝ) (d : E) :
    overlap M C d 0 = -C * deriv (fun t : ℝ => M (t • d)) 0 := by
  simp only [overlap, dslope_same]

private theorem secant_deriv {f : ℝ → ℝ} (ha : AnalyticOnNhd ℝ f univ)
    (hf : f 0 = 0) (t : ℝ) :
    deriv f t = dslope f 0 t + t * deriv (dslope f 0) t := by
  have e : (fun s => s * dslope f 0 s) = f := by
    funext s
    simpa only [smul_eq_mul, sub_zero, hf] using sub_smul_dslope f 0 s
  have hd := (ha.dslope 0 t (mem_univ _)).differentiableAt
  have ht := ((hasDerivAt_id' t).fun_mul hd.hasDerivAt).deriv
  rwa [e, one_mul] at ht

private theorem secant_trace {f : ℝ → ℝ} (ha : AnalyticOnNhd ℝ f univ)
    (hf : f 0 = 0) :
    deriv (deriv f) 0 = 2 * deriv (dslope f 0) 0 := by
  have he : (fun s => dslope f 0 s + s * deriv (dslope f 0) s) = deriv f :=
    funext fun t => (secant_deriv ha hf t).symm
  have hd := ha.dslope 0 0 (mem_univ _)
  have ht := (hd.differentiableAt.hasDerivAt.fun_add
    ((hasDerivAt_id' (0:ℝ)).fun_mul hd.deriv.differentiableAt.hasDerivAt)).deriv
  rw [he,one_mul,zero_mul,add_zero,← two_mul] at ht
  exact ht

namespace CutPotential

variable {M : E → ℝ} {C β : ℝ} {d : E} (h : CutPotential M)

include h

theorem overlap_eq (C : ℝ) (d : E) (hβ : β ≠ 0) :
    overlap M C d β = -C * M (β • d) / β := by
  rw [overlap,dslope_of_ne _ hβ,slope_def_field,zero_smul,h.zero,sub_zero,sub_zero,
    mul_div_assoc]

theorem overlap_analytic (C : ℝ) (d : E) :
    AnalyticOnNhd ℝ (overlap M C d) univ :=
  analyticOnNhd_const.mul ((h.ray_analytic d).dslope 0)

/-- At the trace the slope of the overlap is minus one half the adjoint
Casimir times the trace curvature in the direction of this flow. -/
theorem overlap_trace_deriv (C : ℝ) (d : E) :
    deriv (overlap M C d) 0 = -C / 2 * deriv (deriv fun t : ℝ => M (t • d)) 0 := by
  have ha := h.ray_analytic d
  have h₀ : M ((0:ℝ) • d) = 0 := by simp [h.zero]
  rw [secant_trace ha h₀]
  unfold overlap
  rw [deriv_const_mul _ (ha.dslope 0 0 (mem_univ _)).differentiableAt]
  ring

theorem overlap_deriv_neg (hC : 0 < C) (hd : d ≠ 0) (β : ℝ) :
    deriv (overlap M C d) β < 0 := by
  let f := fun t : ℝ => M (t • d)
  have ha := h.ray_analytic d
  have h₀ : f 0 = 0 := by simp [f,h.zero]
  by_cases hβ : β = 0
  · rw [hβ,h.overlap_trace_deriv]
    exact mul_neg_of_neg_of_pos (by linarith) (h.curvature d hd)
  unfold overlap
  rw [deriv_const_mul _ (ha.dslope 0 β (mem_univ _)).differentiableAt]
  apply mul_neg_of_neg_of_pos (neg_lt_zero.mpr hC)
  have ht := secant_deriv ha h₀ β
  rw [dslope_of_ne _ hβ] at ht
  rcases lt_or_gt_of_ne hβ with hb|hb
  · have hx := (h.ray_strict hd).deriv_lt_slope (mem_univ _) (mem_univ _) hb (h.ray_diff d β)
    rw [slope_comm] at hx
    exact pos_of_mul_neg_right (by linarith) hb.le
  · have hx := (h.ray_strict hd).slope_lt_deriv (mem_univ _) (mem_univ _) hb (h.ray_diff d β)
    exact pos_of_mul_pos_right (by linarith) hb.le

theorem overlap_strictAnti (hC : 0 < C) (hd : d ≠ 0) :
    StrictAnti (overlap M C d) :=
  strictAnti_of_deriv_neg (h.overlap_deriv_neg hC hd)

/-- A possible zero is simple and unique. Its sign is that of the
infinite-temperature overlap, including when both are zero. -/
theorem cancellation (hC : 0 < C) (hd : d ≠ 0) (hz : overlap M C d β = 0) :
    deriv (overlap M C d) β < 0 ∧
    (∀ t, overlap M C d t = 0 ↔ t = β) ∧
    (0 < β ↔ 0 < overlap M C d 0) ∧ (β < 0 ↔ overlap M C d 0 < 0) := by
  have hm := h.overlap_strictAnti hC hd
  refine ⟨h.overlap_deriv_neg hC hd β,fun t => ?_,?_,?_⟩
  · exact ⟨fun ht => hm.injective (ht.trans hz.symm),fun ht => ht.symm ▸ hz⟩
  · simpa only [hz] using (hm.lt_iff_gt (a := β) (b := 0)).symm
  · simpa only [hz] using (hm.lt_iff_gt (a := 0) (b := β)).symm

end CutPotential

end Kpz.ThermalHierarchy
