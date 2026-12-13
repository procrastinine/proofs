module

public import Quench.Three.Characters.ThermalLimit
public import Mathlib.Analysis.Real.Cardinality

/-!
# Separating all the energy and momentum labels by one tilt

At most one tilt identifies any given pair of distinct labels. Thus
an arbitrarily small tilt produces distinct energies with finite
lower sets, suitable for extracting individual coefficients.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Modular

open Spectral Real

variable {a b : Label} {w : ℝ}

theorem Label.tilt_eq (a : Label) (w : ℝ) :
    a.tilt w = 2*π*(exp (π*w)*a.chiralL + exp (-(π*w))*a.chiralR) := by
  rw [Label.tilt,a.energy,a.shift,cosh_eq,sinh_eq]
  ring

theorem Label.chiral_injective (hl : a.chiralL = b.chiralL) (hr : a.chiralR = b.chiralR) :
    a = b := by
  apply a.isolated b
  · rw [a.energy,b.energy,hl,hr]
    norm_num
  rw [a.shift,b.shift,hl,hr]

def badTilt (p : Label × Label) :=
  log ((p.2.chiralR-p.1.chiralR)/(p.1.chiralL-p.2.chiralL)) / (2*π)

theorem tilt_collision (he : a.tilt w = b.tilt w) (hab : a ≠ b) : badTilt (a,b) = w := by
  rw [a.tilt_eq,b.tilt_eq] at he
  have he' := mul_left_cancel₀ (show 2*π ≠ 0 by positivity) he
  have h₀ : exp (2*π*w) * (a.chiralL-b.chiralL) = b.chiralR-a.chiralR := by
    rw [show 2*π*w = π*w+π*w by ring,exp_add]
    have hh := congrArg (fun t : ℝ => exp (π*w)*t) he'
    simp only [mul_add,← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul] at hh
    rw [← exp_add]
    linarith
  have hl : a.chiralL-b.chiralL ≠ 0 := by
    intro h
    rw [h,mul_zero] at h₀
    exact hab (Label.chiral_injective (sub_eq_zero.mp h) (sub_eq_zero.mp h₀.symm).symm)
  unfold badTilt
  rw [← (eq_div_iff hl).mpr h₀,log_exp,mul_div_cancel_left₀ _ (by positivity)]

theorem small_interval {H : ℝ} (hH : 0 < H) :
    ∃ d : ℝ, 0 < d ∧ ∀ w : ℝ, |w| < d → |w| ≤ H ∧ |sinh (π*w)| ≤ 1/4 := by
  have hc : ContinuousAt (fun w : ℝ => |sinh (π*w)|) 0 := by fun_prop
  obtain ⟨δ,hδ,h⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (hc.preimage_mem_nhds (ge_mem_nhds (show |sinh (π*0)| < 1/4 by norm_num)))
  refine ⟨min H δ,lt_min hH hδ,fun w hw => ⟨(hw.trans_le (min_le_left _ _)).le,?_⟩⟩
  exact h (show w ∈ Metric.ball (0:ℝ) δ by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero];exact hw.trans_le (min_le_right _ _))

theorem separating {H : ℝ} (hH : 0 < H) :
    ∃ w : ℝ, |w| ≤ H ∧ |sinh (π*w)| ≤ 1/4 ∧ Function.Injective (fun a : Label => a.tilt w) := by
  obtain ⟨d,hd,h⟩ := small_interval hH
  have hh : ¬ Set.Ioo (-d) d ⊆ Set.range badTilt := by
    intro hi
    exact (show -d < d by linarith).not_ge
      (Cardinal.Real.Ioo_countable_iff.mp ((Set.countable_range badTilt).mono hi))
  obtain ⟨w,hw,hb⟩ := Set.not_subset.mp hh
  have hs := h w (abs_lt.mpr hw)
  exact ⟨w,hs.1,hs.2,fun a b he => by_contra fun ha => hb ⟨(a,b),tilt_collision he ha⟩⟩

theorem finite_tilt (hw : |sinh (π*w)| ≤ 1/4) (r : ℝ) :
    {a : Label | a.tilt w ≤ r}.Finite := by
  refine (Label.finite_below (2*(r+2))).subset ?_
  intro a ha
  change a.tilt w ≤ r at ha
  change a.rate ≤ _
  have hp : 0 ≤ a.rate+1 := (abs_nonneg _).trans a.momentum_bound
  have hm : -(sinh (π*w)*a.momentum) ≤ (1/4)*(a.rate+1) :=
    (neg_le_abs _).trans (by
      rw [abs_mul]
      exact mul_le_mul hw a.momentum_bound (abs_nonneg _) (by norm_num))
  unfold Label.tilt at ha
  linarith [mul_le_mul_of_nonneg_right (one_le_cosh (π*w)) hp,cosh_small hw]

end Quench.Potts.Three.Modular
end
