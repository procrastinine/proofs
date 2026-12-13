module

public import Kpz.Profile.WaveSquareCubicStep
public import Kpz.Profile.WaveSquareJetMoments
public import Kpz.Profile.WaveSquareIncrement

/-!
# Averaging the leading increment

Both orientations have the same linear term. The second-order
coefficients for the multiplier and its inverse have opposite means
after subtracting the constant terms with the signs in the increment.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.Cauchy

open Disk Disk.Table

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] {n : ℕ}

def paint (f : R) (Z : MatrixAt n) : Colours n R := Matrix.of fun i j => Z i j • f

def linearEdge (f : R) (X : Edge n) := paint f (jet X)

def secondEdge (e : Bool) (f : R) (X : Edge n) := paint (f*f) (bend e X)

def paired (f : R) (B : Colours n R) (X : Edge n) := linearEdge f X * B * linearEdge f X

def localChange (e : Bool) (h : ℝ) (f : R) (B : Colours n R) (X : Edge n)
    [NormedAlgebra ℝ R] :=
  predict e h B (linearEdge f X) (secondEdge e f X) (-(secondEdge (!e) f X))

lemma paired_entry (f : R) (B : Colours n R) (X : Edge n) (i j) :
    paired f B X i j = ∑ k, ∑ l, (jet X i l * jet X k j) • (f * B l k * f) := by
  simp only [paired,linearEdge,paint,Matrix.mul_apply,of_apply,Finset.sum_mul,
    smul_mul_assoc,mul_smul_comm,Finset.smul_sum,smul_smul,mul_comm (jet X _ j)]

variable {μ : Measure (Edge n)} (h : IncrementLaw μ)

include h

lemma linearEdge_integrable (f : R) :
    integrable (linearEdge (n:=n) f) μ :=
  fun i j => (jet_moments h.ready h.size_bound i j).integrable.smul_const _

lemma secondEdge_integrable (e : Bool) (f : R) :
    integrable (secondEdge (n:=n) e f) μ :=
  fun i j => (bend_moments h.ready h.size_bound e i j).integrable.smul_const _

lemma paired_integrable (f : R) (B : Colours n R) : integrable (paired f B) μ := by
  intro i j
  simp_rw [paired_entry]
  exact integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
    ((jet_moments h.ready h.size_bound i l).mul (jet_moments h.ready h.size_bound k j)).integrable.smul_const _

variable [NormedAlgebra ℝ R] [CompleteSpace R]

lemma average_linearEdge (f : R) : average (linearEdge f) μ = 0 := by
  ext i j : 1
  simp only [average,linearEdge,paint,Matrix.of_apply,integral_smul_const,h.centered,
    zero_smul,Matrix.zero_apply]

lemma average_secondEdge (e : Bool) (f : R) :
    average (secondEdge e f) μ = -(half n • (block n f * block n f)) := by
  rw [← map_mul]
  ext i j : 1
  simp only [average,secondEdge,paint,Matrix.of_apply,integral_smul_const,h.both,Matrix.neg_apply,
    Matrix.smul_apply,block_entry,Matrix.one_apply]
  by_cases he : i = j <;> simp [he]

lemma average_paired (f : R) (B : Colours n R) : average (paired f B) μ = contraction f B := by
  ext i j : 1
  rw [average,Matrix.of_apply,contraction_entry]
  have hi (k l : Fin n) : Integrable
      (fun X => (jet X i l * jet X k j) • (f * B l k * f)) μ :=
    ((jet_moments h.ready h.size_bound i l).mul (jet_moments h.ready h.size_bound k j)).integrable.smul_const _
  simp_rw [paired_entry]
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun l _ => hi k l)]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_finsetSum _ (fun l _ => hi k l)]
  simp_rw [integral_smul_const,h.covariance]

end Kpz.Profile.UniformColour.Certificate.Square.Cauchy
