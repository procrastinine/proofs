module

public import Quench.Thermal.Crossing.Limit

/-!
# Holomorphic gluing and the spacelike vanishing estimate
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Thermal

open Complex Metric Set
open scoped Real
open Potts.HarmonicBox

variable {a b r d t B C : ℝ} {z : ℂ} {n : ℕ}

variable {V : ℝ → ℂ → ℂ} {F : ℕ → ℝ → ℂ → ℂ} {θ : ℝ}

namespace RotatedTraces

variable (H : RotatedTraces F V)
include H

theorem disk (ha : a ∈ Set.Ioo 0 π) :
    ∃ r M : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < M ∧ ∀ θ t : ℝ, |t| + |π-θ| ≤ a →
      DifferentiableOn ℂ (extended F θ) (ball ((t:ℂ)*I) (2*r)) ∧
      (∀ z ∈ ball ((t:ℂ)*I) (2*r), ‖extended F θ z‖ ≤ M) ∧
      (∀ z ∈ ball ((t:ℂ)*I) (2*r), 0 < z.re → extended F θ z = V θ z) := by
  obtain ⟨b,hab,hb⟩ := exists_between ha.2
  obtain ⟨d,M,hd,hM,h⟩ := H.bounded_limit ⟨ha.1.trans hab,hb⟩
  let r := min d (b-a)/2
  have hr : 0 < r := half_pos (lt_min hd.1 (sub_pos.mpr hab))
  have hr' : 2*r ≤ d := by unfold r;rw [mul_div_cancel₀ _ two_ne_zero];exact min_le_left _ _
  have hr'' : 2*r ≤ b-a := by unfold r;rw [mul_div_cancel₀ _ two_ne_zero];exact min_le_right _ _
  refine ⟨r,M,hr,by linarith [hd.2],hM,?_⟩
  intro θ t ht
  let D := ball ((t:ℂ)*I) (2*r)
  have hD (w : ℂ) (hw : w ∈ D) : |w.im| + |π-θ| ≤ b ∧ |w.re| ≤ d := by
    have hh : ‖w-(t:ℂ)*I‖ < 2*r := by simpa only [D,mem_ball,dist_eq_norm] using hw
    have hx : |w.re| < 2*r := by simpa using (abs_re_le_norm _).trans_lt hh
    have hy : |w.im-t| < 2*r := by simpa using (abs_im_le_norm _).trans_lt hh
    exact ⟨by linarith [abs_sub_abs_le_abs_sub w.im t],hx.le.trans hr'⟩
  have hu (w : ℂ) (hw : w ∈ D) := h θ w (hD w hw).1 (hD w hw).2
  refine ⟨?_,fun z hz => (hu z hz).2.1,fun z hz hx => H.agrees
    ((hD z hz).1.trans_lt hb) ⟨hx,(le_abs_self _).trans ((hD z hz).2.trans hd.2)⟩⟩
  have hd' : ∀ᶠ n : ℕ in atTop, DifferentiableOn ℂ (F n θ) D :=
    .of_forall fun n w hw => (H.holomorphic _ _ _ ((hD w hw).1.trans_lt hb)
      ((hD w hw).2.trans hd.2)).differentiableWithinAt
  have hl : Protocol.LocalBound atTop (fun n => F n θ) D :=
    Protocol.LocalBound.of_bounded isOpen_ball hM
      (.of_forall fun n w hw => (hu w hw).2.2 n)
  exact (hl.uniformOn isOpen_ball hd' (fun z hz => (hu z hz).1)).differentiableOn hd' isOpen_ball

theorem along_axis (ht : |t| + |π-θ| < π) :
    DifferentiableAt ℂ (extended F θ) (t*I) := by
  obtain ⟨a,ha,hp⟩ := exists_between ht
  obtain ⟨r,_,hr,_,_,h⟩ := H.disk
    (show a ∈ Set.Ioo 0 π from ⟨(add_nonneg (abs_nonneg _) (abs_nonneg _)).trans_lt ha,hp⟩)
  exact (h θ t ha.le).1.differentiableAt (ball_mem_nhds _ (by positivity))

theorem spacelike (ha : a ∈ Set.Ioo 0 π) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ θ t x : ℝ, |t| + |π-θ| ≤ a → 0 < x → x < r →
      |(V θ (x+t*I)).im| ≤ C*x := by
  obtain ⟨r,M,hr,_,hM,h⟩ := H.disk ha
  refine ⟨r,M/r,hr,by positivity,?_⟩
  intro θ t x ht hx hx'
  obtain ⟨hd,hb,hv⟩ := h θ t ht
  have hd' : dist ((x:ℂ)+t*I) (t*I) = x := by
    rw [dist_eq_norm,add_sub_cancel_right,norm_real,Real.norm_eq_abs,abs_of_pos hx]
  have hu := Protocol.disk_lipschitz_on hd hr hb (mem_ball.mpr (hd'.trans_lt hx'))
  rw [hd',dist_eq_norm,hv _ (mem_ball.mpr (hd'.trans_lt (by linarith))) (by simpa using hx)] at hu
  have hh := (abs_im_le_norm _).trans hu
  rwa [sub_im,(H.axis (ht.trans_lt ha.2)).1,sub_zero] at hh

end RotatedTraces

end Quench.Thermal
end
