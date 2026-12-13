import Kpz.Profile.WaveSquareUniformEntries
import Kpz.Profile.WaveSquareEnvelopeAlgebra

/-!
# Integrable bounds for the random matrix functions

Passing from pointwise to locally uniform estimates costs a fixed factor
in the radius. No constants from this step appear in the quantitative
bound on the rectangle.
-/

noncomputable section

open Matrix Filter Metric MeasureTheory Set
open scoped Topology ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Disk

variable {n : ℕ} {ν : ProbabilityMeasure (Table n)}

theorem UniformEntries.local_bound (h : UniformEntries (fun _ => ν))
    (ha : ∀ᵐ A ∂(ν : Measure (Table n)), A.Factorization) :
    Local (ν : Measure (Table n)) := by
  classical
  intro e o R a b k
  let i : Address n := (e,o,a,b)
  let r := 2*(|R|+1)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨C,hC⟩ := h k r i
  let F (A : Table n) (z : ℂ) := if A.Factorization then (A i z)^(2*k) else 0
  have he (z) : (fun A => ‖F A z‖) =ᵐ[(ν : Measure (Table n))]
      (fun A => ‖A i z‖^(2*k)) := by
    filter_upwards [ha] with A hA
    simp only [F,hA,↓reduceIte,norm_pow]
  have hd (A z) (_ : ‖z‖ ≤ r) : DifferentiableAt ℂ (F A) z := by
    by_cases hA : A.Factorization
    · simp only [F,hA,↓reduceIte]
      exact (hA.entire i z).pow _
    simp only [F,hA,↓reduceIte]
    exact differentiableAt_const _
  have hm (z) (_ : ‖z‖ ≤ r) : Measurable (fun A => F A z) :=
    Measurable.ite Table.closed.measurableSet
      (((continuous_eval_const z).comp (continuous_apply i)).measurable.pow_const _) measurable_const
  obtain ⟨hb,_⟩ := envelope_integral hr hd
    (fun z hz => (hC 0 z hz).1.congr (he z).symm) hm
    (fun z hz => (integral_congr_ae (he z)).le.trans (hC 0 z hz).2)
  refine ⟨_,hb.const_mul 4,?_⟩
  filter_upwards [ha] with A hA
  intro z hz
  have h₀ : ‖z‖ ≤ 3*r/4 := by
    unfold r
    linarith [mem_closedBall_zero_iff.mp hz,le_abs_self R,abs_nonneg R]
  have hf := inner hr (hd A) h₀
  rw [show F A z = (A i z)^(2*k) by simp only [F,hA,↓reduceIte],norm_pow] at hf
  exact hf

end Kpz.Profile.UniformColour.Certificate.Square.Disk

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square Square.Disk

variable {n : ℕ} [NeZero n] {T : Bool → ℝ} {ν : ProbabilityMeasure (Table n)}

theorem SquareLaw.local_bound (h : SquareLaw T ν) (hT : ∀ e, 0 ≤ T e) :
    Local (ν : Measure (Table n)) := (h.entries hT).local_bound h.factored

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
