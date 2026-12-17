import Kpz.ThermalHierarchy.Reversal

/-!
# A zero of a secant and a stationary point

A tangent parallel to the initial level anywhere in the space of
parameters detects a return to that level on the line through zero.
Strict convexity then singles out one stationary point on this line.
-/

noncomputable section
open Set

namespace Kpz.ThermalHierarchy
namespace CutPotential

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {M : E → ℝ} {C : ℝ}
    (p : CutPotential M) {x : E} {β : ℝ}
include p

theorem stationary_between (hC : 0 < C) (hβ : overlap M C x β = 0) :
    ∃ t : ℝ, direction M (t • x) x = 0 ∧
      ((β = 0 ∧ t = 0) ∨ t ∈ Set.Ioo 0 β ∨ t ∈ Set.Ioo β 0) := by
  have hc : Continuous (fun t : ℝ => M (t • x)) :=
    continuous_iff_continuousAt.mpr (fun t => (p.ray_analytic x t (mem_univ t)).continuousAt)
  by_cases hz : β = 0
  · subst β
    rw [overlap_zero] at hβ
    refine ⟨0,?_,Or.inl ⟨rfl,rfl⟩⟩
    rw [direction_ray]
    exact (mul_eq_zero.mp hβ).resolve_left (neg_ne_zero.mpr hC.ne')
  rw [p.overlap_eq C x hz,div_eq_zero_iff] at hβ
  have he : M ((0:ℝ) • x) = M (β • x) := by
    rw [zero_smul,p.zero]
    exact ((mul_eq_zero.mp (hβ.resolve_right hz)).resolve_left (neg_ne_zero.mpr hC.ne')).symm
  rcases lt_or_gt_of_ne hz with h|h
  · obtain ⟨t,ht,hd⟩ := exists_deriv_eq_zero h hc.continuousOn he.symm
    exact ⟨t,(direction_ray ..).trans hd,Or.inr (.inr ht)⟩
  · obtain ⟨t,ht,hd⟩ := exists_deriv_eq_zero h hc.continuousOn he
    exact ⟨t,(direction_ray ..).trans hd,Or.inr (.inl ht)⟩

theorem zero_of_stationary (hC : 0 < C) {y : E} (hy : direction M y x = 0) :
    ∃ β, overlap M C x β = 0 := by
  by_cases hx : x = 0
  · exact ⟨0,by simp [hx]⟩
  rw [p.zero_iff hC hx]
  rcases lt_trichotomy 0 (overlap M C x 0) with h|h|h
  · exact .inr ⟨y+x,mul_pos h (hy ▸ p.direction_increases hx y)⟩
  · exact .inl h.symm
  · have hl := p.direction_increases hx (y-x)
    rw [sub_add_cancel,hy] at hl
    exact .inr ⟨y-x,mul_pos_of_neg_of_neg h hl⟩

theorem stationary_unique (hx : x ≠ 0) {t s : ℝ}
    (ht : direction M (t • x) x = 0) (hs : direction M (s • x) x = 0) : t = s := by
  have ha : StrictMono (fun a : ℝ => direction M (a • x) x) := by
    intro a b hab
    have he := (p.line_strict hx 0).strictMonoOn_deriv (fun t _ => p.line_diff 0 x t)
      (mem_univ a) (mem_univ b) hab
    simpa only [zero_add, direction_ray] using he
  exact ha.injective (ht.trans hs.symm)

end CutPotential

namespace Drift
variable {M χ : Flows → ℝ} {C : ℝ} {u : Flows →ₗ[ℝ] (Flows → ℝ)}
    (D : Drift χ u) (S : Static M χ C) (R : Regular M)
include S R D

theorem velocity_match (h : ℝ) (c x : Flows) :
    direction M x (h • axis 0 + shift c) = 0 ↔ u c x / χ x = -h := by
  rw [R.add,R.scale,S.exchange,D.gradient S R,div_eq_iff (S.positive x).ne']
  have hn : -2/C ≠ 0 := div_ne_zero (by norm_num) S.casimir.ne'
  rw [show h * (-2/C * χ x) + -2/C * u c x = -2/C * (u c x - -h * χ x) by ring,
    mul_eq_zero,or_iff_right hn,sub_eq_zero]

theorem stationary_test (h : ℝ) (c : Flows) :
    (∃ β, overlap M C (h • axis 0 + shift c) β = 0) ↔ ∃ x, u c x / χ x = -h := by
  simp only [← D.velocity_match S R]
  constructor
  · rintro ⟨β,hβ⟩
    obtain ⟨t,ht,_⟩ := S.potential.stationary_between S.casimir hβ
    exact ⟨_,ht⟩
  · rintro ⟨x,hx⟩
    exact S.potential.zero_of_stationary S.casimir hx

theorem match_on_line {h : ℝ} {c : Flows} {β : ℝ}
    (hd : h • axis 0 + shift c ≠ 0) (hβ : overlap M C (h • axis 0 + shift c) β = 0) :
    let d := h • axis 0 + shift c
    ∃ t : ℝ, (∀ s : ℝ, u c (s • d) / χ (s • d) = -h ↔ s = t) ∧
      ((β = 0 ∧ t = 0) ∨ t ∈ Set.Ioo 0 β ∨ t ∈ Set.Ioo β 0) := by
  obtain ⟨t,ht,hI⟩ := S.potential.stationary_between S.casimir hβ
  refine ⟨t,fun s => ?_,hI⟩
  rw [← D.velocity_match S R]
  exact ⟨fun hs => S.potential.stationary_unique hd hs ht,fun e => e.symm ▸ ht⟩

end Drift
end Kpz.ThermalHierarchy
