module

public import Quench.Thermal.Corner.Outer

/-!
# Rotating the signed estimate to the left edge of a rectangle
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Thermal.Corner

open Complex Metric MeasureTheory
open scoped Real
open Potts.HarmonicBox

variable {δ ε s p u R c y : ℝ} {z : ℂ} {K : ℂ → ℂ} {H : ℝ → ℝ}

theorem bottom_integral {g : ℂ → ℂ}
    (hd : δ ≤ 1) (hc : ContinuousOn (fun x : ℝ => g x) (Set.Icc δ 1))
    (h : ∀ x ∈ Set.Ioc δ 1, (g x).re ≤ 0) : (∫ x : ℝ in δ..1, g x).re ≤ 0 := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hd).mp
    (hc.intervalIntegrable_of_Icc (μ := volume) hd)
  rw [intervalIntegral.integral_of_le hd]
  have he : ∫ x in Set.Ioc δ 1, (g x).re = (∫ x in Set.Ioc δ 1, g x).re := integral_re hi
  rw [← he]
  exact integral_nonpos_of_ae ((ae_restrict_mem measurableSet_Ioc).mono h)

theorem rect {g : ℂ → ℂ} (hd : δ ∈ Set.Ioc 0 1)
    (hg : DifferentiableOn ℂ g (box δ 1 0 1))
    (hb : ∀ x ∈ Set.Ioc δ 1, (g x).re ≤ 0) (hR : 0 ≤ R)
    (hr : ∀ z ∈ farEdges, ‖g z‖ ≤ R) :
    (∫ y in Set.Ioc (0:ℝ) 1, I*g (δ+y*I)).re ≤ 2*R := by
  have he := integral_boundary_rect_eq_zero_of_differentiableOn g
    ⟨δ,0⟩ ⟨1,1⟩ (hg.mono (by
      intro z hz
      rw [mem_reProdIm,Set.uIcc_of_le hd.2,Set.uIcc_of_le zero_le_one] at hz
      exact ⟨hz.1.1,hz.1.2,hz.2⟩))
  simp only [ofReal_zero,zero_mul,add_zero,ofReal_one,one_mul,smul_eq_mul] at he
  have hb' := bottom_integral hd.2 (g := g) (hg.continuousOn.comp continuous_ofReal.continuousOn
    (by intro x hx;simpa [box] using hx)) hb
  have ht : ‖∫ x : ℝ in δ..1, g (x+I)‖ ≤ R := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := R) ?_).trans ?_
    · intro x hx
      rw [Set.uIoc_of_le hd.2] at hx
      exact hr _ (by simp [farEdges,box,hd.1.le.trans hx.1.le,hx.2])
    rw [abs_of_nonneg (sub_nonneg.mpr hd.2)]
    exact mul_le_of_le_one_right hR (by linarith [hd.1])
  have hv : ‖I * ∫ y : ℝ in 0..1, g (1+y*I)‖ ≤ R := by
    rw [norm_mul,norm_I,one_mul]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := R) ?_).trans ?_
    · intro y hy
      rw [Set.uIoc_of_le zero_le_one] at hy
      exact hr _ (by simp [farEdges,box,hy.1.le,hy.2])
    simp
  rw [← intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_const_mul,
    ← sub_eq_zero.mp he,add_re,sub_re]
  linarith [(abs_le.mp ((abs_re_le_norm _).trans ht)).1,(re_le_norm _).trans hv]

theorem Data.rectangle (h : Data K H) (hs : s ≤ 5) (hp : p ≤ s) :
    ∃ M : ℝ, 0 < M ∧ ∀ ε : ℝ, 0 < ε → ∀ δ ∈ Set.Ioc (0:ℝ) 1,
      (∫ y in Set.Ioc (0:ℝ) 1, edge K δ ε s p y).re ≤ M := by
  obtain ⟨M,hM,hm⟩ := h.outer hs hp
  refine ⟨2*M,by positivity,?_⟩
  intro ε he δ hd
  exact rect hd (fun _ hz => (h.test_diff s p he hd.1 hz).differentiableWithinAt)
    (fun _ hx => h.test_bottom _ _ _ he (hd.1.trans hx.1) hx.2)
    hM.le (hm δ ⟨hd.1.le,hd.2⟩ _ he)

end Quench.Thermal.Corner
end
