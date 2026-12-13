module

public import Kpz.Profile.WaveSquareTrace

/-!
# Averaging two occurrences of the same input

The matrix of the intervening operator is arbitrary. One pairing of
the four coordinates of the Haar line takes its partial trace and
the other leaves the operator itself, with coefficient d⁻².
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.Cauchy

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] {d : ℕ}

def input (f : R) (x : Fin d → ℂ) : Colours d R :=
  Matrix.of fun i j => Line.noise x i j • f

def sandwich (f : R) (B : Colours d R) (x : Fin d → ℂ) :=
  input f x * B * input f x

def contraction (f : R) (B : Colours d R) : Colours d R :=
  ((d:ℂ)⁻¹^2) • (block d f * B * block d f) - block d (f * av B * f)

lemma sandwich_entry (f : R) (B : Colours d R) (x : Fin d → ℂ) (i j) :
    sandwich f B x i j =
    ∑ k, ∑ l, (Line.noise x i l * Line.noise x k j) • (f * B l k * f) := by
  simp only [sandwich,input,Matrix.mul_apply,of_apply,Finset.sum_mul,
    smul_mul_assoc,mul_smul_comm,Finset.smul_sum,smul_smul,mul_comm (Line.noise x _ j)]

lemma contraction_entry (f : R) (B : Colours d R) (i j) :
    contraction f B i j =
    ∑ k, ∑ l, ((d:ℂ)⁻¹^2 * (1:Line.M d) i l * (1:Line.M d) k j -
      (d:ℂ)⁻¹ * (1:Line.M d) i j * (1:Line.M d) k l) • (f * B l k * f) := by
  simp only [contraction,Matrix.sub_apply,Matrix.smul_apply,block_right,block_left,
    block_entry,av_apply,Matrix.trace,Matrix.diag_apply,Matrix.one_apply,sub_smul,
    Finset.sum_sub_distrib]
  by_cases he : i=j
  · subst j
    simp [Finset.mul_sum,Finset.sum_mul,Finset.smul_sum]
  simp [he]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → Fin d → ℂ}

lemma sandwich_integrable (h : UnitaryLaw μ X) (f : R) (B : Colours d R) :
    integrable (fun ω => sandwich f B (X ω)) μ := by
  intro i j
  simp_rw [sandwich_entry]
  exact integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
    (h.noise_integrable i l k j).smul_const _

theorem average_sandwich [NormedAlgebra ℝ R] [CompleteSpace R] (h : UnitaryLaw μ X) (f : R) (B : Colours d R) :
    average (fun ω => sandwich f B (X ω)) μ = contraction f B := by
  ext i j : 1
  rw [average,Matrix.of_apply,contraction_entry]
  simp_rw [sandwich_entry]
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun l _ =>
    (h.noise_integrable i l k j).smul_const _)]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_finsetSum _ (fun l _ => (h.noise_integrable i l k j).smul_const _)]
  simp_rw [integral_smul_const,h.noise_covariance]

end Kpz.Profile.UniformColour.Certificate.Square.Cauchy


