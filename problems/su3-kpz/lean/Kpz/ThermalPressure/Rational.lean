import Kpz.ThermalPressure.Tilt

/-!
# Analytic extensions of all finite linear combinations of source derivatives
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


open ThermalHierarchy

variable {F : Family d} {site : RowIndex d} {atoms : AtomTable} {edge : ℕ → ℂ → ℂ}

def species (F : Family d) (j : ℕ) : Family d := fun i => iteratedDeriv j (F i)

def rationalSource (F : Family d) (c : Flows) :=
  ∑ n ∈ c.support, ((c n:ℂ)*(-1)^n) • species F n

lemma Hol.jet_analytic (h : Hol F) (j : ℕ) : Hol (species F j) := by
  induction j with
  | zero => rw [show species F 0 = F from funext fun i => by simp [species]];exact h
  | succ j ih =>
    refine Remote.mono ih fun i z hz => ?_
    rw [species,iteratedDeriv_succ]
    exact hz.deriv

lemma far_source (hm : SourceModel site atoms edge) :
    Hol (siteSource site atoms edge) := by
  apply Hol.layers
  intro a
  have hs := site.1.isLt
  have he := (hm.data.total hm.fusion (by omega) (by omega) a).order.analytic
  refine he.mono fun n z hz => ?_
  have hv : siteSource site atoms edge (a,n) =
      fun y => (massFactor a n:ℂ)*reduced d (view (weighted (siteLayers site atoms)) a) n y := by
    rw [siteSource_eq]
    exact funext fun y => (restore _ a n y).symm
  rw [hv]
  exact (analyticAt_const (v:=(massFactor a n:ℂ))).fun_mul hz

theorem rational_far (hm : SourceModel site atoms edge) (c : Flows) :
    Far (rationalSource (siteSource site atoms edge) c) := by
  unfold rationalSource
  refine Far.sum _ _ fun j _ => Far.smul ?_ _
  refine ⟨(far_source hm).jet_analytic j,?_⟩
  have hg : Growth 2 (4+j) (species (siteSource site atoms edge) j) :=
    Growth.from_tail fun a => hm.decay a j
  exact hg.relax (by omega) (by omega)

lemma source_axis (hm : SourceModel site atoms edge) (i : RowIndex d) (u : ℝ) :
    AnalyticAt ℂ (siteSource site atoms edge i) (u:ℂ) ∧
      (siteSource site atoms edge i u).im = 0 := by
  by_cases hi : i = site
  · subst i
    obtain ⟨G,hG⟩ := hm.pole
    exact ⟨hG.analytic u,hG.real u⟩
  · exact ⟨(hm.regular i hi).analytic _ (inside_real u),(hm.regular i hi).real u⟩

lemma source_jets (hm : SourceModel site atoms edge)
    (i : RowIndex d) (u : ℝ) (j : ℕ) :
    AnalyticAt ℂ (species (siteSource site atoms edge) j i) (u:ℂ) ∧
      (species (siteSource site atoms edge) j i u).im = 0 := by
  induction j generalizing u with
  | zero => simpa [species] using source_axis hm i u
  | succ j ih =>
    have he := (ih u).1
    unfold species
    rw [iteratedDeriv_succ]
    exact ⟨he.deriv,zero_imag_deriv he.differentiableAt.hasDerivAt.comp_ofReal
      (fun y => (ih y).2)⟩

lemma rational_axis (hm : SourceModel site atoms edge) (c : Flows)
    (i : RowIndex d) (u : ℝ) :
    rationalSource (siteSource site atoms edge) c i u =
      (source (siteSource site atoms edge) c i u : ℂ) := by
  simp only [rationalSource,source_coord,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : species (siteSource site atoms edge) j i u =
      ((iteratedDeriv j (siteSource site atoms edge i) (u:ℂ)).re : ℂ) :=
    Complex.ext rfl (by rw [(source_jets hm i u j).2,Complex.ofReal_im])
  rw [he,mul_assoc]

end Kpz.ThermalPressure
