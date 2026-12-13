module

public import Quench.Three.Contour.Box

/-!
# Constructing a chart around a regular endpoint

The translation identities need only hold as germs at one regular
endpoint. By uniqueness they extend throughout the overlap. The
larger compact rectangle ensures that only finitely many zeros enter
each factorization.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Complex
namespace Quench.Potts.Contour

open Set

namespace Recurrence

variable {ι : Type*} (R : Recurrence ι) {z : ℂ} {U V : Set ℂ}

theorem X_analytic (h : ∀ i, AnalyticAt ℂ (R.field i) z) (i : ι) : AnalyticAt ℂ (R.X i) z :=
  (R.graph.neighbors i).analyticAt_fun_prod fun j _ => h j

theorem plus_analytic (h : ∀ i, AnalyticAt ℂ (R.field i) (z-R.shift)) (i : ι) :
    AnalyticAt ℂ (R.plus i) z :=
  (h i).comp (f := fun w => w-R.shift) (analyticAt_id.sub analyticAt_const)

theorem minus_analytic (h : ∀ i, AnalyticAt ℂ (R.field i) (z+R.shift)) (i : ι) :
    AnalyticAt ℂ (R.minus i) z :=
  (h i).comp (f := fun w => w+R.shift) (analyticAt_id.add analyticAt_const)

theorem chart_rect (hu : Rectangular U) (hv : IsCompact V) (hc : IsPreconnected V)
    (hs : U ⊆ V) (hz : z ∈ U) (hz' : z-R.shift ∈ U) (hr : R.Regular z)
    (hf : ∀ w ∈ V, ∀ i, AnalyticAt ℂ (R.field i) w)
    (hg : ∀ w ∈ V, ∀ i, AnalyticAt ℂ (R.minus i) w)
    (hl : R.graph.ZeroRule U R.field R.minus) (hr' : R.graph.ZeroRule U R.minus R.field)
    (ha : ∀ i ∈ R.active, ∀ᶠ w in 𝓝 z, R.plus i w * R.minus i w = 1-R.X i w)
    (hi : ∀ i ∉ R.active, ∀ᶠ w in 𝓝 z, R.plus i w * R.minus i w = 1) :
    ∃ H : R.Chart, H.U = U := by
  have fac (f : ℂ → ℂ) (h : AnalyticOnNhd ℂ f V) (hne : f z ≠ 0) :
      Nonempty (Factors U f) :=
    factors_of_finite hu hz (fun w hw => h w (hs hw)) hne
      ((finite_zeros h hc hv (hs hz) hne).subset fun _ hw => ⟨hs hw.1,hw.2⟩)
  have hF (i : ι) := fac (R.field i) (fun _ hw => hf _ hw i) (hr i).1
  have hG (i : ι) := fac (R.minus i) (fun _ hw => hg _ hw i) (hr i).2.2
  let T := {w | w ∈ U ∧ w-R.shift ∈ U}
  have ht : IsPreconnected T := (Chart.convex_inter_shift hu.convex _).isPreconnected
  have hzT : z ∈ T := ⟨hz,hz'⟩
  have hm (i : ι) : AnalyticOnNhd ℂ (fun w => R.plus i w * R.minus i w) T := by
    intro w hw
    exact (R.plus_analytic (hf _ (hs hw.2)) i).mul (hg _ (hs hw.1) i)
  refine ⟨⟨U,hu,z,hz,fun i => (hF i).some,fun i => (hG i).some,hl,hr',?_,?_⟩,rfl⟩
  · intro w hw hw' i he
    have hd : AnalyticOnNhd ℂ (fun w => 1-R.X i w) T :=
      fun _ hw => analyticAt_const.sub (R.X_analytic (hf _ (hs hw.1)) i)
    exact (hm i).eqOn_of_preconnected_of_eventuallyEq hd ht hzT (ha _ he) ⟨hw,hw'⟩
  intro w hw hw' i he
  have hd : AnalyticOnNhd ℂ (fun _ => (1 : ℂ)) T := fun _ _ => analyticAt_const
  exact (hm i).eqOn_of_preconnected_of_eventuallyEq hd ht hzT (hi _ he) ⟨hw,hw'⟩

end Recurrence

end Quench.Potts.Contour
end
