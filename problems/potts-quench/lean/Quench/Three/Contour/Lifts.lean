module

public import Quench.Three.Contour.Integral
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Analytic choices of logarithm at a point

The logarithm and its derivative are needed along short straight
segments. It suffices that both the analyticity and the exponential
identity hold in some neighborhood of each point.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Complex
namespace Quench.Potts.Contour

structure LogAt (f A : ℂ → ℂ) (z : ℂ) : Prop where
  analytic : AnalyticAt ℂ A z
  lifts : ∀ᶠ w in 𝓝 z, exp (A w) = f w

namespace LogAt

variable {f g A B : ℂ → ℂ} {z : ℂ}

theorem eq (h : LogAt f A z) : exp (A z) = f z := h.lifts.self_of_nhds

theorem branch (h : LogAt f A z) : BranchAt f A z := ⟨h.analytic.differentiableAt,h.lifts⟩

theorem nearby (h : LogAt f A z) : ∀ᶠ w in 𝓝 z, LogAt f A w := by
  filter_upwards [h.analytic.eventually_analyticAt,eventually_eventually_nhds.mpr h.lifts]
    with w ha he
  exact ⟨ha,he⟩

theorem sub (h : LogAt f A z) (h' : LogAt g B z) :
    LogAt (fun w => f w / g w) (fun w => A w - B w) z :=
  ⟨h.analytic.sub h'.analytic,(h.branch.sub h'.branch).lifts⟩

theorem translate {d : ℂ} (h : LogAt f A (z+d)) :
    LogAt (fun w => f (w+d)) (fun w => A (w+d)) z := by
  have hd : AnalyticAt ℂ (fun w => w+d) z := analyticAt_id.add analyticAt_const
  exact ⟨h.analytic.comp (f := fun w => w+d) hd,hd.continuousAt.eventually h.lifts⟩

theorem congr (h : LogAt f A z) (he : f =ᶠ[𝓝 z] g) : LogAt g A z :=
  ⟨h.analytic,(h.branch.congr he).lifts⟩

theorem principal (hf : AnalyticAt ℂ f z) (hz : f z ∈ slitPlane) :
    LogAt f (fun w => log (f w)) z :=
  ⟨hf.clog hz,(BranchAt.principal hf.differentiableAt hz).lifts⟩

end LogAt

end Quench.Potts.Contour
end
