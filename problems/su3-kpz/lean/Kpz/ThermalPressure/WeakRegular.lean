import Kpz.ThermalPressure.WeakGreen

/-!
# Adding a pressure term regular on the closed strip
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}

open scoped ContDiff

variable {f g u v : ℂ → ℂ} {D E : (ℝ → ℂ) → ℂ} {φ : ℝ → ℂ}


lemma weak_regular (h : ∀ z, Jet.Strip.inside z → AnalyticAt ℂ f z) :
    WeakRim f (stripSum f (1/2)) 0 := by
  have ha (x : ℝ) : AnalyticAt ℂ (stripSum f (1/2)) x := by
    have hp := h (x + Complex.I*(↑(1/2:ℝ):ℂ)) (by norm_num [Jet.Strip.inside])
    have hm := h (x - Complex.I*(↑(1/2:ℝ):ℂ)) (by norm_num [Jet.Strip.inside])
    exact (hp.comp (f:=fun z => z + Complex.I*(↑(1/2:ℝ):ℂ))
      (analyticAt_id.add analyticAt_const)).add
      (hm.comp (f:=fun z => z - Complex.I*(↑(1/2:ℝ):ℂ)) (analyticAt_id.sub analyticAt_const))
  refine ⟨fun z hz => h z hz.le,ha,fun φ hφ hc => ?_⟩
  let p := fun (y u : ℝ) => φ u * stripSum f y u
  have hs : ContinuousOn (Function.uncurry p) (Set.Icc (0:ℝ) (1/2) ×ˢ Set.univ) := by
    rintro ⟨y,u⟩ ⟨⟨hy,hy'⟩,_⟩
    have hp := h (u + Complex.I*y) (by simpa [Jet.Strip.inside,abs_of_nonneg hy] using hy')
    have hm := h (u - Complex.I*y) (by simpa [Jet.Strip.inside,abs_of_nonneg hy] using hy')
    refine ContinuousAt.continuousWithinAt ?_
    exact (hφ.continuous.continuousAt.comp (x:=(y,u)) (f:=Prod.snd) continuousAt_snd).mul
      ((hp.continuousAt.comp (x:=(y,u)) (f:=fun x : ℝ × ℝ => x.2 + Complex.I * x.1) (by fun_prop)).add
        (hm.continuousAt.comp (x:=(y,u)) (f:=fun x : ℝ × ℝ => x.2 - Complex.I * x.1) (by fun_prop)))
  have hh : ∀ y x, y ∈ Set.Icc (0:ℝ) (1/2) → x ∉ tsupport φ → p y x = 0 := by
    intro y x _ hx
    have hz : φ x = 0 := by
      by_contra hn
      exact hx (subset_closure (show x ∈ Function.support φ from hn))
    simp [p,hz]
  have hp := continuousOn_integral_of_compact_support (μ:=volume) (f:=p) hc hs hh
  rw [Pi.zero_apply,add_zero]
  have ht := (show Tendsto (fun y => axisPairing φ (stripSum f y)) (𝓝[Set.Icc 0 (1/2:ℝ)] (1/2))
      (𝓝 (axisPairing φ (stripSum f (1/2)))) from hp _ (by norm_num))
  refine ht.mono_left ?_
  exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with x hx hx'
    exact ⟨hx'.le,(show x < 1/2 from hx).le⟩))

lemma WeakRim.congr (h : WeakRim f g D) (hv : ∀ x : ℝ, AnalyticAt ℂ v x)
    (he : ∀ x : ℝ, g x = v x) : WeakRim f v D := by
  refine ⟨h.strip,hv,fun φ hφ hc => ?_⟩
  have hφ' : axisPairing φ g = axisPairing φ v :=
    integral_congr_ae <| Eventually.of_forall fun x => congrArg (φ x * ·) (he x)
  rw [←hφ']
  exact h.tendsto φ hφ hc

end Kpz.ThermalPressure
