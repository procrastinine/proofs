module

public import Kpz.Profile.WaveSquareCasimir
public import Kpz.Profile.WaveSquareStepError
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Partial trace over colours

The entries of a colour matrix may themselves be operators. A scalar
operator acts on each colour by the same map. It can be taken in or
out of the trace on either side, with the order of the factors
unchanged.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.Cauchy

abbrev Colours (d : ℕ) (R : Type*) := Matrix (Fin d) (Fin d) R

variable {R : Type*} [NormedRing R] {d : ℕ}

def block (d : ℕ) : R →+* Colours d R := Matrix.scalar _

lemma block_left (f : R) (B : Colours d R) (i j : Fin d) :
    (block d f * B) i j = f * B i j := by
  rw [block,Matrix.scalar_apply,Matrix.diagonal_mul]

lemma block_right (f : R) (B : Colours d R) (i j : Fin d) :
    (B * block d f) i j = B i j * f := by
  rw [block,Matrix.scalar_apply,Matrix.mul_diagonal]

lemma block_entry (f : R) (i j : Fin d) :
    block d f i j = if i=j then f else 0 := by
  rw [block,Matrix.scalar_apply,Matrix.diagonal_apply]

variable [NormedAlgebra ℂ R]

def av : Colours d R →L[ℂ] R :=
  (d:ℂ)⁻¹ • (⟨Matrix.traceLinearMap _ ℂ R,
    by exact continuous_id.matrix_trace⟩ : Colours d R →L[ℂ] R)

lemma av_apply (B : Colours d R) : av B = (d:ℂ)⁻¹ • Matrix.trace B := rfl

lemma av_left (f : R) (B : Colours d R) : av (block d f * B) = f * av B := by
  simp only [av_apply,Matrix.trace,Matrix.diag_apply,block_left,mul_smul_comm,Finset.mul_sum]

lemma av_right (f : R) (B : Colours d R) : av (B * block d f) = av B * f := by
  simp only [av_apply,Matrix.trace,Matrix.diag_apply,block_right,smul_mul_assoc,Finset.sum_mul]

lemma av_block [NeZero d] (f : R) : av (block d f) = f := by
  simp only [av_apply,Matrix.trace,Matrix.diag_apply,block_entry,ite_true,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℂ]
  rw [inv_smul_smul₀ (by exact_mod_cast NeZero.ne d)]

lemma av_one [NeZero d] : av (1 : Colours d R) = 1 := by
  rw [← map_one (block d : R →+* Colours d R),av_block]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def integrable (F : Ω → Colours d R) (μ : Measure Ω) : Prop :=
  ∀ i j, Integrable (fun ω => F ω i j) μ

def average [NormedAlgebra ℝ R] (F : Ω → Colours d R) (μ : Measure Ω) : Colours d R :=
  Matrix.of fun i j => ∫ ω, F ω i j ∂μ

variable [NormedAlgebra ℝ R]

theorem av_average {F : Ω → Colours d R} (hf : integrable F μ) :
    av (average F μ) = ∫ ω, av (F ω) ∂μ := by
  simp only [av_apply,average,Matrix.trace,Matrix.diag_apply,Matrix.of_apply,
    integral_smul,integral_finsetSum _ (fun i _ => hf i i)]

end Kpz.Profile.UniformColour.Certificate.Square.Cauchy

