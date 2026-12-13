module

public import Quench.Three.Characters.Axis

/-!
# Simultaneous inversion of the two-temperature partition function

The positive oblique trace supplies a real interval at each fixed
right temperature. Two applications of the identity theorem continue
this relation to independent complex arguments.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Modular

open Complex
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped Real

variable {z t : ℂ} {x y : ℝ}

theorem upper_identity {F G : ℂ → ℂ}
    (hF : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ F z)
    (hG : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ G z)
    (hy : 0 < y) (he : ∀ᶠ x : ℝ in 𝓝 y, F (axis x) = G (axis x))
    (hz : 0 < z.im) : F z = G z := by
  have hd {H : ℂ → ℂ} (h : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ H z) :
      AnalyticOnNhd ℂ H upperHalfPlaneSet :=
    DifferentiableOn.analyticOnNhd (fun z hz => (h z hz).differentiableWithinAt)
      isOpen_upperHalfPlaneSet
  have hc : Convex ℝ upperHalfPlaneSet := convex_halfSpace_gt imLm.isLinear 0
  have ha : Tendsto axis (𝓝[≠] y) (𝓝[≠] (axis y)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(show Continuous axis by unfold axis;fun_prop).continuousAt
      |>.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    intro h
    exact (show x ≠ y from hx) (by simpa using congrArg im h)
  refine (hd hF).eqOn_of_preconnected_of_frequently_eq (hd hG) hc.isPreconnected
    (show axis y ∈ upperHalfPlaneSet from by simpa [upperHalfPlaneSet] using hy)
    (ha.frequently ?_) hz
  exact (he.filter_mono nhdsWithin_le_nhds).frequently

theorem inverse_diff (hz : 0 < z.im) :
    DifferentiableAt ℂ (fun u : ℂ => -(1/u)) z := by
  have hn : z ≠ 0 := by intro h;simp [h] at hz
  fun_prop

theorem series_S (hz : 0 < z.im) (ht : 0 < t.im) :
    series z t = series (-(1/z)) (-(1/t)) := by
  have h (y : ℝ) (hy : 0 < y) : series z (axis y) = series (-(1/z)) (-(1/axis y)) := by
    have hy' : 0 < (axis y).im := by simpa using hy
    exact upper_identity (F := fun u => series u (axis y))
      (G := fun u => series (-(1/u)) (-(1/axis y)))
      (fun _ hu => (series_diff hu hy').1)
      (fun u hu => (series_diff (pos_inverse hu) (pos_inverse hy')).1.comp u
        (g := fun r => series r (-(1/axis y))) (inverse_diff hu))
      hy (axis_inversion hy) hz
  exact upper_identity (F := series z) (G := fun v => series (-(1/z)) (-(1/v)))
    (fun _ hv => (series_diff hz hv).2)
    (fun v hv => (series_diff (pos_inverse hz) (pos_inverse hv)).2.comp v
      (g := series (-(1/z))) (inverse_diff hv))
    ht ((lt_mem_nhds ht).mono h) ht

theorem series_swap_S (hz : 0 < z.im) (ht : 0 < t.im) :
    series (-(1/z)) t = series z (-(1/t)) := by
  simpa only [one_div,inv_neg,inv_inv,neg_neg] using series_S (pos_inverse hz) ht

end Quench.Potts.Three.Modular
end
