import Kpz.ThermalPressure.PoissonPrior
import Kpz.ThermalPressure.GreenBounds

/-!
# The physical contact at arbitrary order in the rational hierarchy
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


open ThermalHierarchy
open scoped ContDiff
variable {site : RowIndex d} {atoms : AtomTable} {edge : ℕ → ℂ → ℂ}
  {F : Family d} {D : ℝ → ℝ}

/-- The polynomial ∑ cⱼ(−∂)ʲ evaluated on the strip Poisson kernel. -/
def stripSource (c : Flows) : ℝ → ℝ :=
  ∑ j ∈ c.support, (c j * (-1:ℝ)^j) • iteratedDeriv j Jet.strip

def stripProfile (c : Flows) (r : ℕ) : ℝ → ℝ :=
  (-1:ℝ)^r • iteratedDeriv r (stripSource c)

lemma strip_jet_smooth (j : ℕ) : ContDiff ℝ ∞ (iteratedDeriv j Jet.strip) := by
  induction j with
  | zero => simpa using strip_smooth
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have hh : ContDiff ℝ (∞+1) (iteratedDeriv j Jet.strip) := by simpa using ih
    exact hh.deriv'

lemma stripSource_smooth (c : Flows) : ContDiff ℝ ∞ (stripSource c) := by
  rw [show stripSource c = fun x => ∑ j ∈ c.support, (c j*(-1:ℝ)^j) • iteratedDeriv j Jet.strip x by
    funext x; rw [stripSource,Finset.sum_apply];simp]
  exact ContDiff.sum fun j _ => (strip_jet_smooth j).const_smul (c j*(-1:ℝ)^j)

lemma poisson_rational (h : SourceModel site atoms edge) (c : Flows) :
    let F := rationalSource (siteSource site atoms edge) c
    PoissonGreen site F (priorWeight*F) ((2*π) • stripSource c) := by
  dsimp only
  let F := siteSource site atoms edge
  let t := fun j : ℕ => c j * (-1:ℝ)^j
  let g := fun j => (t j:ℂ) • species F j
  let k := fun j => (2*π) • (t j • iteratedDeriv j Jet.strip)
  have hs (j : ℕ) : PoissonGreen site (g j) (priorWeight*g j) (k j) := by
    have hp := (source_poisson h).prior_higher (weak_source h).smooth
      (source_estimates h) (contDiff_const.mul strip_smooth) j
    have hk : (t j) • iteratedDeriv j (fun x => 2*π*Jet.strip x) = k j := by
      funext x
      simp only [k,iteratedDeriv_const_mul_field, Pi.smul_apply,smul_eq_mul]
      ring
    rw [←hk]
    simpa only [g,mul_smul_comm] using hp.smul (t j)
  have he : rationalSource F c = ∑ j ∈ c.support, g j := by
    simp [g,rationalSource,t]
  have hb : (2*π) • stripSource c = ∑ j ∈ c.support, k j := by
    rw [stripSource,Finset.smul_sum]
  rw [he,hb,Finset.mul_sum]
  exact PoissonGreen.sum _ _ _ _ fun j _ => hs j

lemma rational_estimates (h : SourceModel site atoms edge) (c : Flows) (j : ℕ) :
    AxisBound 2 (4+j) (species (rationalSource (siteSource site atoms edge) c) j) := by
  have he : GreenExpansion (rationalSource (siteSource site atoms edge) c)
      (ratio d (site.1.val+1) (site.2+1) * c 0) :=
    ⟨_,Remote.all fun _ _ _ => rfl,(rational_far h c).1, green_source h c⟩
  exact he.jet_bound (source_regular h c) j

lemma prior_profile (h : SourceModel site atoms edge) (c : Flows) (r : ℕ) :
    let F := species (rationalSource (siteSource site atoms edge) c) r
    PoissonGreen site F (priorWeight*F)
      (((-1:ℝ)^r*(2*π)) • stripProfile c r) := by
  have ht := (poisson_rational h c).prior_higher (source_regular h c)
    (rational_estimates h c) ((stripSource_smooth c).const_smul (2*π)) r
  convert ht using 1
  funext u
  simp only [stripProfile,Pi.smul_apply,smul_eq_mul,iteratedDeriv_const_smul_field]
  rw [mul_right_comm, ←mul_assoc ((-1:ℝ)^r), ←mul_pow]
  simp [mul_comm]

end Kpz.ThermalPressure
