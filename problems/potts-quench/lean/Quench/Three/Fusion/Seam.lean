module

public import Quench.Three.Fusion.Periodic
public import Quench.Three.Fusion.QShift

/-!
# The translated strips determine a single constant

Agreement at two vertical lines suffices. One period consists of a
central piece of Z followed by a translated piece of C. The identities
on the lines and analyticity extend the constant on this period to
both full domains.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Set

variable {Z C : ℂ → ℂ}

theorem joined_constant
    (hz : AnalyticOnNhd ℂ Z (window (3/2))) (hc : AnalyticOnNhd ℂ C (window 2))
    (bz : ∀ z ∈ window (3/2), ‖Z z‖ ≤ 50) (bc : ∀ z ∈ window 2, ‖C z‖ ≤ 7)
    (hl : ∀ z : ℂ, z.re = -3/4 → Z z = C (z+5/2))
    (hr : ∀ z : ℂ, z.re = 3/4 → Z z = C (z-5/2)) :
    ∃ c, EqOn C (fun _ => c) (window 2) ∧ EqOn Z (fun _ => c) (window (3/2)) := by
  let F := cut (3/4) Z (fun z => C (z-5/2))
  let a : ℝ := -3/4
  have hz' (z : ℂ) (h : z.re ∈ Icc a (a+5)) (hz : z.re ≤ 3/4) :
      z ∈ window (3/2) := by
    simp [window,abs_lt]
    unfold a at h
    constructor <;> linarith [h.1]
  have hc' (z : ℂ) (h : z.re ∈ Icc a (a+5)) (hc : 3/4 ≤ z.re) :
      z-5/2 ∈ window 2 := by
    simp [window,abs_lt]
    unfold a at h
    constructor <;> linarith [h.2]
  have ha (z : ℂ) (h : z.re ∈ Icc a (a+5)) : AnalyticAt ℂ F z := by
    refine analytic_cut (fun hh => hz _ (hz' _ h hh)) (fun hh => ?_) hr
    exact (hc _ (hc' _ h hh)).comp (f := fun w : ℂ => w-5/2)
      ((show Differentiable ℂ (fun w : ℂ => w-5/2) by fun_prop).analyticAt _)
  have hb (z : ℂ) (h : z.re ∈ Icc a (a+5)) : ‖F z‖ ≤ 50 := by
    unfold F
    rcases le_total z.re (3/4) with h₁ | h₁
    · rw [cut_left h₁]
      exact bz z (hz' _ h h₁)
    rw [cut_right h₁ hr]
    exact (bc _ (hc' _ h h₁)).trans (by norm_num)
  have he (z : ℂ) (h : z.re = a) : F z = F (z+(5:ℝ)) := by
    unfold F
    unfold a at h
    rw [cut_left (by linarith : z.re ≤ 3/4),
      cut_right (by norm_num [h] : 3/4 ≤ (z+(5:ℝ)).re) hr, hl _ h]
    push_cast
    rw [show z+5-5/2 = z+5/2 by ring]
  obtain ⟨c,hF⟩ := periodic_constant (by norm_num : (0:ℝ)<5) ha he hb
  refine ⟨c,?_,?_⟩
  · refine window_unique (by norm_num : (0:ℝ)<2)
      (fun _ h => (hc _ h).differentiableAt) (fun _ _ => differentiableAt_const _) ?_
    intro z h
    have h₁ : (z+5/2).re ∈ Ico a (a+5) := by norm_num [a,h]
    have h₂ := hF (z+5/2) h₁
    unfold F at h₂
    rw [cut_right (by norm_num [h] : 3/4 ≤ (z+5/2).re) hr, add_sub_cancel_right] at h₂
    exact h₂
  refine window_unique (by norm_num : (0:ℝ)<3/2)
    (fun _ h => (hz _ h).differentiableAt) (fun _ _ => differentiableAt_const _) ?_
  intro z h
  have h₁ := hF z (by norm_num [a,h])
  unfold F at h₁
  rw [cut_left (by linarith : z.re ≤ 3/4)] at h₁
  exact h₁

end Quench.Potts.Three.Spectral
end
