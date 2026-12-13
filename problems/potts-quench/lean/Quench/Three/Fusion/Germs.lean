module

public import Quench.Three.Fusion.Chain

/-!
# Analyticity in a neighborhood of the contour

The bulk factor is required to be analytic at each point of the
closed central strip. Uniqueness on vertical lines then extends the
product identity BC = W through its edges. No global continuation
of the bulk pressure is needed.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Contour Inversion Complex

namespace Level

variable {n : ℕ} (L : Level n) (β : Bulk ell) {t s : ℂ}

theorem B_analytic (h : t ∈ strip) : AnalyticAt ℂ (L.B β) t :=
  ((L.V_diff.analyticAt _).comp (f := fun z => z+1/2)
    ((show Differentiable ℂ (fun z : ℂ => z+1/2) by fun_prop).analyticAt t)).div
    ((P_analytic β h).pow _) (pow_ne_zero _ (P_ne β t))

theorem C_analytic (h : |t.re| < 2) : AnalyticAt ℂ (L.C β) t := by
  have hd : DifferentiableOn ℂ (L.C β) (window 2) := by
    intro w hw
    have hx : |w.re| < 2 := hw
    exact (L.C_diff β (by linarith) (.inl (by linarith))).differentiableWithinAt
  exact hd.analyticOnNhd (window_open 2) _ h

theorem z_analytic (h : |t.re| < 2) : AnalyticAt ℂ L.z t := by
  have hd : DifferentiableOn ℂ L.z (window 2) :=
    fun _ h => (L.z_diff (.inl h)).differentiableWithinAt
  exact hd.analyticOnNhd (window_open 2) _ h

theorem w_analytic (h : |t.re| < 3/2) : AnalyticAt ℂ L.w t := by
  have hd : DifferentiableOn ℂ L.w (window (3/2)) :=
    fun _ h => (L.w_diff (.inl h)).differentiableWithinAt
  exact hd.analyticOnNhd (window_open (3/2)) _ h

theorem BC_germ (h : t ∈ strip) :
    ∀ᶠ w in 𝓝 t, L.B β w * L.C β w = L.w w := by
  have ht : |t.re| ≤ 1/2 := h
  exact germ_on_line rfl ((L.B_analytic β h).mul (L.C_analytic β (by linarith)))
    (L.w_analytic (by linarith)) (fun w hw => L.BC β (by rw [strip]; simpa [hw] using ht))

theorem field_analytic (h : t ∈ strip) (i : Fin 4) : AnalyticAt ℂ (L.field β i) t := by
  have ht : |t.re| ≤ 1/2 := h
  have ha : AnalyticAt ℂ scale t :=
    ((show Differentiable ℂ (fun z : ℂ => sin ((Real.pi/2 : ℝ)*z)) by fun_prop).analyticAt t).div
      ((show Differentiable ℂ (fun z : ℂ => cos ((Real.pi/2 : ℝ)*z)) by fun_prop).analyticAt t)
      (scale_denom h)
  fin_cases i
  · exact analyticAt_const.mul (ha.pow _)
  · exact L.B_analytic β h
  · exact (L.z_analytic (by linarith)).neg
  · exact (L.C_analytic β (by linarith)).neg

structure Good (t : ℂ) : Prop where
  off : t.im ≠ 0
  width : |t.re| < 1
  nonzero : scale t ≠ 0
  analytic : ∀ i, AnalyticAt ℂ (L.field β i) t
  pair : L.B β t * L.C β t = L.w t

theorem good_germ (h : t ∈ strip) (ht : t.im ≠ 0) :
    ∀ᶠ w in 𝓝 t, L.Good β w := by
  have hs : |t.re| ≤ 1/2 := h
  have hw : t ∈ window 1 := by change |t.re| < 1; linarith
  have hn : scale t ≠ 0 := scale_ne h fun he => ht (he ▸ rfl)
  filter_upwards [(window_open 1).mem_nhds hw,
    continuous_im.continuousAt.eventually_ne ht,(scale_diff h).continuousAt.eventually_ne hn,
    eventually_all.mpr fun i => (L.field_analytic β h i).eventually_analyticAt,
    L.BC_germ β h] with w h₁ h₂ h₃ h₄ h₅
  exact ⟨h₂,h₁,h₃,h₄,h₅⟩

end Level

end Quench.Potts.Three.Spectral
end
