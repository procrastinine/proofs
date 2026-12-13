import Kpz.Profile.CoherentOrbit
import Kpz.Profile.CoherentTensor

/-!
# Resolution from irreducibility

An equivariant rank-one projection has scalar mean on an irreducible
unitary orbit. Its trace determines this scalar, giving the exact
resolution for the coherent family. The orbit may be a proper subset
of the compact space of projections.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix MeasureTheory Kpz.CurrentBound Kpz.Rows.Gate
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

variable {d ι : Type} [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (P : Plane d) (F : Plane d → Matrix ι ι ℂ) (hc : Continuous F)

def orbitMean : Matrix ι ι ℂ :=
  Matrix.of fun i j => ∫ Q, F Q i j ∂orbitLaw P

include hc

lemma orbitMean_right (A : Matrix ι ι ℂ) (i j : ι) :
    (orbitMean P F * A) i j = ∫ Q, (F Q * A) i j ∂orbitLaw P := by
  simp only [Matrix.mul_apply, orbitMean, of_apply]
  rw [integral_finsetSum]
  · simp only [integral_mul_const]
  intro k _
  apply Coherent.integrable_cont
  fun_prop

lemma orbitMean_left (A : Matrix ι ι ℂ) (i j : ι) :
    (A * orbitMean P F) i j = ∫ Q, (A * F Q) i j ∂orbitLaw P := by
  simp only [Matrix.mul_apply, orbitMean, of_apply]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  intro k _
  apply Coherent.integrable_cont
  fun_prop

lemma orbitMean_trace (ht : ∀ Q ∈ orbit P, trace (F Q) = 1) :
    trace (orbitMean P F) = 1 := by
  have h : trace (orbitMean P F) = ∫ Q, trace (F Q) ∂orbitLaw P := by
    simp only [trace, diag_apply, orbitMean, of_apply]
    rw [integral_finsetSum]
    intro i _
    apply Coherent.integrable_cont
    fun_prop
  rw [h, integral_congr_ae (g := fun _ => (1 : ℂ))
    ((orbitLaw_supported P).mono ht), integral_const]
  simp

lemma orbitMean_commute (u : unitaryGroup d ℂ) (A : Matrix ι ι ℂ)
    (he : ∀ Q ∈ orbit P, F (rotatePlane u Q) * A = A * F Q) :
    Commute (orbitMean P F) A := by
  apply Matrix.ext
  intro i j
  rw [orbitMean_right P F hc, orbitMean_left P F hc]
  have h := orbitLaw_invariant P u
  have h₁ : Continuous (fun Q => (F Q * A) i j) := by fun_prop
  have h₂ := integral_map (μ := orbitLaw P) h.measurable.aemeasurable h₁.aestronglyMeasurable
  rw [h.map_eq] at h₂
  refine h₂.trans (integral_congr_ae ?_)
  filter_upwards [orbitLaw_supported P] with Q hQ
  exact congrArg (fun X : Matrix ι ι ℂ => X i j) (he Q hQ)

omit hc in
def ScalarCommutant (A : unitaryGroup d ℂ → Matrix ι ι ℂ) : Prop :=
  ∀ M : Matrix ι ι ℂ, (∀ u, Commute M (A u)) → ∃ c : ℂ, M = c • 1

lemma orbitMean_identity (A : unitaryGroup d ℂ → Matrix ι ι ℂ)
    (he : ∀ u, ∀ Q ∈ orbit P, F (rotatePlane u Q) * A u = A u * F Q)
    (hi : ScalarCommutant A) (ht : ∀ Q ∈ orbit P, trace (F Q) = 1) :
    orbitMean P F = (Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ) := by
  obtain ⟨c, hc'⟩ := hi (orbitMean P F) fun u => orbitMean_commute P F hc u _ (he u)
  have h := orbitMean_trace P F hc ht
  rw [hc', trace_smul, smul_eq_mul, trace_one] at h
  exact hc'.trans (congrArg (· • (1 : Matrix ι ι ℂ)) (eq_inv_of_mul_eq_one_left h))

/-- A coherent resolution from an equivariant pure state on one orbit. -/
def orbitFrame (A : unitaryGroup d ℂ → Matrix ι ι ℂ)
    (he : ∀ u, ∀ Q ∈ orbit P, F (rotatePlane u Q) * A u = A u * F Q)
    (hi : ScalarCommutant A) (ht : ∀ Q ∈ orbit P, trace (F Q) = 1)
    (hh : ∀ Q ∈ orbit P, (F Q)ᴴ = F Q)
    (hp : ∀ Q ∈ orbit P, F Q * F Q = F Q) : Coherent ι (Plane d) (orbitLaw P) where
  proj Q := F (retract P Q)
  cont := hc.comp (retract_continuous P)
  herm Q := hh _ (retract_mem P Q)
  idem Q := hp _ (retract_mem P Q)
  tr Q := ht _ (retract_mem P Q)
  resolve := by
    apply Coherent.resolve_of_entries _ (hc.comp (retract_continuous P))
    intro i j
    have h : (∫ Q, F (retract P Q) i j ∂orbitLaw P) = orbitMean P F i j := by
      apply integral_congr_ae
      filter_upwards [orbitLaw_supported P] with Q hQ
      rw [retract_of_mem P hQ]
    exact h.trans (congrArg (fun M : Matrix ι ι ℂ => M i j)
      (orbitMean_identity P F hc A he hi ht))

end Kpz.Profile.Scatter
