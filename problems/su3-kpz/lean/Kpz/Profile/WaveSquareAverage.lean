module

public import Kpz.Profile.WaveSquareLead

/-!
# Averaging operator matrices in fixed coordinates

Finite sums permit all expectations to be taken entry by entry. The
two products in a commutator act on opposite sides of the mean.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory

namespace Kpz.Profile.UniformColour.Certificate.Square.Cauchy

variable {R : Type*} [NormedRing R] {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {F G : Ω → Colours d R}

namespace integrable

lemma add (hf : integrable F μ) (hg : integrable G μ) :
    integrable (fun ω => F ω + G ω) μ := fun i j => (hf i j).add (hg i j)

lemma sub (hf : integrable F μ) (hg : integrable G μ) :
    integrable (fun ω => F ω - G ω) μ := fun i j => (hf i j).sub' (hg i j)

lemma const [IsFiniteMeasure μ] (A : Colours d R) :
    integrable (fun _ => A) μ := fun _ _ => integrable_const _

lemma left (hf : integrable F μ) (B : Colours d R) :
    integrable (fun ω => B * F ω) μ :=
  fun i j => integrable_finsetSum Finset.univ fun k _ => (hf k j).const_mul (B i k)

lemma right (hf : integrable F μ) (B : Colours d R) :
    integrable (fun ω => F ω * B) μ :=
  fun i j => integrable_finsetSum Finset.univ fun k _ => (hf i k).mul_const (B k j)

end integrable

variable [NormedAlgebra ℂ R] [NormedAlgebra ℝ R]

lemma average_add (hf : integrable F μ) (hg : integrable G μ) :
    average (fun ω => F ω + G ω) μ = average F μ + average G μ := by
  ext i j : 1
  simp only [average,Matrix.add_apply,of_apply,integral_add (hf i j) (hg i j)]

lemma average_sub (hf : integrable F μ) (hg : integrable G μ) :
    average (fun ω => F ω - G ω) μ = average F μ - average G μ := by
  ext i j : 1
  simp only [average,Matrix.sub_apply,of_apply,integral_sub (hf i j) (hg i j)]

lemma average_const [CompleteSpace R] [IsProbabilityMeasure μ] (B : Colours d R) : average (fun _ => B) μ = B := by
  ext i j : 1
  simp [average]

lemma average_left (hf : integrable F μ) (B : Colours d R) :
    average (fun ω => B * F ω) μ = B * average F μ := by
  ext i j : 1
  simp only [average,Matrix.mul_apply,of_apply]
  rw [integral_finsetSum _ (fun k _ => (hf k j).const_mul (B i k))]
  apply Finset.sum_congr rfl
  intro k _
  exact integral_const_mul_of_integrable (hf k j)

lemma average_right (hf : integrable F μ) (B : Colours d R) :
    average (fun ω => F ω * B) μ = average F μ * B := by
  ext i j : 1
  simp only [average,Matrix.mul_apply,of_apply]
  rw [integral_finsetSum _ (fun k _ => (hf i k).mul_const (B k j))]
  apply Finset.sum_congr rfl
  intro k _
  exact integral_mul_const_of_integrable (hf i k)

end Kpz.Profile.UniformColour.Certificate.Square.Cauchy
