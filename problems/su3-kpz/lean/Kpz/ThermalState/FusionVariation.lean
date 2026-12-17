import Kpz.ThermalState.Fusion

/-!
# Logarithmic variations of a strip family
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


/-- A local holomorphic extension in the coefficient and rapidity together. -/
def Holomorphic (Z : ℝ → Family d) : Prop :=
  ∀ (t : ℝ) (i : RowIndex d) z, Jet.Strip.inside z →
    ∃ g : ℂ × ℂ → ℂ, AnalyticAt ℂ g ((t:ℂ), z) ∧
      ∀ᶠ p : ℝ × ℂ in 𝓝 (t,z), g ((p.1:ℂ),p.2) = Z p.1 i p.2

structure Regular (Z : ℝ → Family d) : Prop where
  holomorphic : Holomorphic Z
  nonzero : ∀ t i z, Jet.Strip.inside z → Z t i z ≠ 0
  positive : ∀ t i (u : ℝ), 0 < (Z t i u).re ∧ (Z t i u).im = 0

/-- Derivative along the real line in parameter space. -/
def variation (Z : ℝ → Family d) (t : ℝ) : Family d :=
  fun i z => deriv (fun x => Z x i z) t

def first (Z : ℝ → Family d) (t : ℝ) : Family d :=
  fun i z => variation Z t i z / Z t i z

def second (Z : ℝ → Family d) := variation (first Z)

def realPart (z : Family d) : Field d := fun i u => (z i u).re

variable {t : ℝ} {i : RowIndex d} {z : ℂ} {Z : ℝ → Family d}

lemma partial_at {g : ℂ × ℂ → ℂ} (hg : AnalyticAt ℂ g ((t:ℂ), z))
    (he : ∀ᶠ p : ℝ × ℂ in 𝓝 (t,z), g ((p.1:ℂ),p.2) = Z p.1 i p.2) :
    HasDerivAt (fun x => Z x i z) (fderiv ℂ g ((t:ℂ),z) (1,0)) t := by
  have hh := (hasDerivAt_id' (t:ℂ)).prodMk (hasDerivAt_const (t:ℂ) z)
  have hm : HasFDerivAt g (fderiv ℂ g ((t:ℂ),z)) ((t:ℂ),z) :=
    hg.differentiableAt.hasFDerivAt
  have hx := hm.comp_hasDerivAt (f:=fun x : ℂ => (x,z)) (t:ℂ) hh
  apply hx.comp_ofReal.congr_of_eventuallyEq
  have ht : Tendsto (fun r : ℝ => (r,z)) (𝓝 t) (𝓝 (t,z)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  exact (ht.eventually he).mono fun _ hu => hu.symm

lemma Holomorphic.slice (h : Holomorphic Z) (t : ℝ) (i : RowIndex d)
    (hz : Jet.Strip.inside z) : AnalyticAt ℂ (Z t i) z := by
  obtain ⟨g,hg,he⟩ := h t i z hz
  have h₀ : AnalyticAt ℂ (fun x : ℂ => ((t:ℂ),x)) z := analyticAt_const.prod analyticAt_id
  refine (hg.fun_comp h₀).congr ?_
  have ht : Tendsto (fun x : ℂ => (t,x)) (𝓝 z) (𝓝 (t,z)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact ht.eventually he

lemma Holomorphic.derivative (h : Holomorphic Z) (t : ℝ) (i : RowIndex d)
    (hz : Jet.Strip.inside z) :
    HasDerivAt (fun x => Z x i z) (variation Z t i z) t := by
  obtain ⟨g,hg,he⟩ := h t i z hz
  exact (partial_at hg he).differentiableAt.hasDerivAt

lemma Holomorphic.vary (h : Holomorphic Z) : Holomorphic (variation Z) := by
  intro t i z hz
  obtain ⟨g,hg,he⟩ := h t i z hz
  let L : ((ℂ × ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (1,0)
  refine ⟨fun p => L (fderiv ℂ g p),(L.analyticAt _).fun_comp hg.fderiv,?_⟩
  have ht : Tendsto (fun p : ℝ × ℂ => ((p.1:ℂ),p.2)) (𝓝 (t,z)) (𝓝 ((t:ℂ),z)) :=
    (Complex.continuous_ofReal.comp continuous_fst).continuousAt.prodMk_nhds
      continuous_snd.continuousAt
  filter_upwards [ht.eventually hg.eventually_analyticAt,he.eventually_nhds] with p hp hm
  exact (partial_at hp hm).deriv.symm

lemma Regular.first (h : Regular Z) : Holomorphic (Fusion.first Z) := by
  intro t i z hz
  obtain ⟨g,hg,he⟩ := h.holomorphic t i z hz
  obtain ⟨f,hf,hd⟩ := h.holomorphic.vary t i z hz
  have hn : g ((t:ℂ),z) ≠ 0 := he.self_of_nhds.trans_ne (h.nonzero _ _ _ hz)
  refine ⟨fun p => f p / g p,hf.div hg hn,?_⟩
  filter_upwards [he,hd] with p hp hq
  rw [Fusion.first,hp,hq]

lemma Regular.second (h : Regular Z) : Holomorphic (Fusion.second Z) := h.first.vary

end Kpz.ThermalState.Fusion
