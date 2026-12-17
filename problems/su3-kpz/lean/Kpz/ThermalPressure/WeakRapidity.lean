import Kpz.ThermalPressure.WeakRapid

/-!
# The source derivative in the shifted rapidity equation
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


open scoped ContDiff
open ThermalHierarchy

variable {F G M X P : Family d} {site : RowIndex d}
variable {D E : (ℝ → ℂ) → ℂ}

def rapidTilt (Z : ℝ → Family d) (M : Family d) (a c : Flows) (t : ℝ) :=
  charge (logRapid (Z t)) (species (rationalSource M (a+t • c)) 1)

variable {Z : ℝ → Family d} {a c : Flows} {t : ℝ} {atoms : AtomTable}
    {edge : ℕ → ℂ → ℂ} (h : Regular Z) (hm : SourceModel site atoms edge)
    (he : ∀ s, Equation (Z s) (line (source (siteSource site atoms edge) a)
      (source (siteSource site atoms edge) c) s))

include h hm

lemma rapidTilt_axis (a c : Flows) (t : ℝ) (i : RowIndex d) (u : ℝ) :
    let M := siteSource site atoms edge
    rapidTilt Z M a c t i u = species (tiltJet Z M a c t 0) 1 i u := by
  simp only [species,iteratedDeriv_one]
  exact (tiltJet_rapid h hm a c t i u).deriv.symm

lemma rapidTilt_real (a c : Flows) (t : ℝ) :
    RealAxis (rapidTilt Z (siteSource site atoms edge) a c t) := by
  intro i u
  apply zero_imag_deriv (tiltJet_rapid h hm a c t i u).comp_ofReal
  intro x
  rw [tiltJet_value h hm]
  rfl

include he

lemma rapidTilt_error (t : ℝ) (i : RowIndex d) (u : ℝ) :
    let M := siteSource site atoms edge
    let P := mixedWeight (tiltJet Z M a c t 0)
    defect (logRapid (Z t)) i u = ((P-priorWeight)*rapidTilt Z M a c t : Family d) i u := by
  let M := siteSource site atoms edge
  let Y := tilt (logarithm (Z t)) (line (source M a) (source M c) t) i
  have hd : HasDerivAt Y (rapidTilt Z M a c t i u).re u := by
    have heq : (fun x : ℝ => (tiltJet Z M a c t 0 i x).re) = Y := by
      funext x
      rw [tiltJet_value h hm,Complex.ofReal_re,source_line]
    rw [←heq]
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (tiltJet_rapid h hm a c t i u).comp_ofReal
  have hy := (log_mix (base_mem i) hd).sub (hd.const_mul (base i))
  have hx := logRapid_error h t i u
  have hi : currentError (logRapid (Z t)) i u =
      (tilted (base i) (Y u) - base i) * (rapidTilt Z M a c t i u).re := by
    rw [sub_mul]
    apply hx.unique
    exact hy.congr_of_eventuallyEq (Eventually.of_forall fun x => value_error h he i x)
  have hr : ((rapidTilt Z M a c t i u).re:ℂ) = rapidTilt Z M a c t i u :=
    Complex.ext rfl (rapidTilt_real h hm a c t i u).symm
  dsimp only
  rw [defect_axis (logRapid_strip h t) (logRapid_real h t),hi,Pi.mul_apply,Pi.mul_apply,
    Pi.sub_apply,Pi.sub_apply,priorWeight,tiltJet_probability h hm,source_line,
    Complex.ofReal_mul,Complex.ofReal_sub,hr]
  rfl

omit h hm he in
lemma contact_deriv (c : Flows) (x : ℂ) :
    (fun φ => (-1:ℂ)^1 * (x • contact c 0) (iteratedDeriv 1 φ)) = (-x) • contact c 1 := by
  funext φ
  simp only [Pi.smul_apply,smul_eq_mul,contact,Nat.add_zero,iteratedDeriv_zero,
    iteratedDeriv_succ',pow_one,neg_mul,one_mul]

theorem weak_rapidity (t : ℝ) :
    let M := siteSource site atoms edge
    let F := rapidTilt Z M a c t
    let P := mixedWeight (tiltJet Z M a c t 0)
    WeakGreen site F (P*F) ((-((2*π:ℝ):ℂ)) • contact (a+t • c) 1) := by
  have hd := (weak_rational hm (a+t • c)).prior_higher 1
  rw [contact_deriv] at hd
  exact hd.tangent (logRapid_strip h t) (tiltJet_smooth h hm a c t) (rapidTilt_error h hm he t)

end Kpz.ThermalPressure
