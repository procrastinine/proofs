import Kpz.ThermalPressure.RealIncoming

/-!
# The strip equation for derivatives of the tracial source
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


open ThermalState.Fusion (realPart)
open scoped ContDiff

variable {site : RowIndex d} {F G : Family d} {D : ℝ → ℝ}
  {atoms : AtomTable} {edge : ℕ → ℂ → ℂ}

lemma prior_deriv (h : SmoothAxis F) (j : ℕ) (i : RowIndex d) (u : ℝ) :
    let Y := fun n : ℕ => (priorWeight : Family d) * species F n
    HasDerivAt (realPart (hor (species F j - Y j)+ver (Y j)) i)
      (realPart (hor (species F (j+1) - Y (j+1))+ver (Y (j+1))) i u) u := by
  dsimp only
  have hf (a : RowIndex d) : HasDerivAt (species F j a) (species F (j+1) a u) u := by
    simp only [species,iteratedDeriv_succ]
    exact (h.jet j a u).differentiableAt.hasDerivAt
  have hg (a : RowIndex d) : HasDerivAt ((priorWeight * species F j : Family d) a)
      ((priorWeight * species F (j+1) : Family d) a u) u :=
    (hf a).const_mul (base a:ℂ)
  have hh := (HasDerivAt.fun_sum (u:=H i) fun a _ => (hf a).sub (hg a)).add
    (HasDerivAt.fun_sum (u:=V i) fun a _ => hg a)
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ hh.comp_ofReal

lemma PoissonGreen.prior_higher (h : PoissonGreen site F (priorWeight*F) D)
    (hh : SmoothAxis F) (hg : ∀ j, AxisBound 2 (4+j) (species F j))
    (hd : ContDiff ℝ ∞ D) (j : ℕ) :
    PoissonGreen site (species F j) (priorWeight * species F j) (iteratedDeriv j D) := by
  induction j with
  | zero => simpa [show species F 0 = F by funext i;simp [species]] using h
  | succ j ih =>
    intro i
    have hf (x : ℝ) : HasDerivAt (if i = site then iteratedDeriv j D else 0)
        ((if i = site then iteratedDeriv (j+1) D else 0) x) x := by
      split
      · rw [iteratedDeriv_succ]
        exact (hd.differentiable_iteratedDeriv j (WithTop.coe_lt_coe.mpr
          (ENat.natCast_lt_top j)) x).hasDerivAt
      exact hasDerivAt_const x 0
    obtain ⟨A,hA⟩ := (hg (j+1)).prior_incoming i
    exact (ih i).differentiate (fun x => hh.real_deriv i x j) (prior_deriv hh j i) hf
      (((hh.jet _).incoming (hh.jet _).prior).real_continuous i) hA

lemma source_estimates (h : SourceModel site atoms edge) (j : ℕ) :
    AxisBound 2 (4+j) (species (siteSource site atoms edge) j) := by
  have hf := (weak_source h).smooth
  exact ((WidthBounds.from_tail (q:=4+j) (F:=species (siteSource site atoms edge) j)
    (fun a => h.decay a j)).axis (hf.jet j) (Remote.all fun _ _ _ _ => rfl)).1

lemma strip_smooth : ContDiff ℝ ∞ Jet.strip := by
  have hp : ContDiff ℝ ∞ (fun x : ℝ => 2 * Real.cosh (π*x)) :=
    contDiff_const.mul (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id))
  exact hp.inv fun _ => by positivity

lemma source_poisson (h : SourceModel site atoms edge) :
    let F := siteSource site atoms edge
    PoissonGreen site F (priorWeight * F) (fun x => 2*π*Jet.strip x) := by
  dsimp only
  intro i
  have hs := source_estimates h 0
  rw [show species (siteSource site atoms edge) 0 = siteSource site atoms edge by
      funext i;simp [species]] at hs
  have hf := (weak_source h).smooth
  obtain ⟨A,hA⟩ := hs.prior_incoming i
  refine ⟨Jet.extend_integrand ((hf.incoming hf.prior).real_continuous i).measurable hA,
    fun x => ?_⟩
  simpa only [ite_apply,Pi.zero_apply] using source_extension h i x

end Kpz.ThermalPressure
