module

public import Kpz.Profile.WaveSquareBlockWard

/-!
# Exact quadratic normalization of the colour trace

Summing the mixed entries gives the averaged idempotence identity.
After passing from a projection p to 2p−1, its right-hand side is
the identity operator, at every finite colour count.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.Cauchy

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]

def reflect (p : R) := (2:ℂ) • p - 1

lemma reflect_square (p : R) :
    reflect p * reflect p = 1 - (4:ℂ) • (p*(1-p)) := by
  simp only [reflect,mul_sub,sub_mul,mul_one,one_mul,mul_smul_comm,smul_mul_assoc]
  module

variable {n : ℕ} [NeZero n]

lemma partial_product (B : Colours n R) :
    av B * (1-av B) = ((n:ℂ)⁻¹)^2 • ∑ i, ∑ j, B i i * (1-B) j j := by
  rw [← av_one (d:=n) (R:=R),← map_sub]
  rw [av_apply,av_apply,mul_smul_comm,smul_mul_assoc,smul_smul,sq]
  simp only [Matrix.trace,Matrix.diag_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : Ω → Colours n R}

omit [NeZero n] in
lemma Moments.av (h : Moments A μ) :
    Integrable (fun ω => Cauchy.av (A ω)) μ := by
  exact Cauchy.av.integrable_comp h.finite

variable [IsFiniteMeasure μ]

lemma Moments.defect (h : Moments A μ) :
    Integrable (fun ω => Cauchy.av (A ω) * (1-Cauchy.av (A ω))) μ := by
  simp_rw [partial_product]
  exact (integrable_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum Finset.univ fun j _ => diagonal_product h i j).smul (((n:ℂ)⁻¹)^2)

variable [CompleteSpace R]

theorem Twists.idempotence (ht : Twists A μ) (h : Moments A μ) :
    (∫ ω, av (A ω) * (1-av (A ω)) ∂μ) = 0 := by
  simp_rw [partial_product]
  rw [integral_smul,integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ (fun j _ => diagonal_product h i j))]
  simp_rw [integral_finsetSum _ (fun j _ => diagonal_product h _ j),ht.pair h]
  simp

omit [IsFiniteMeasure μ] in
theorem Twists.involution [IsProbabilityMeasure μ] (ht : Twists A μ) (h : Moments A μ) :
    (∫ ω, reflect (av (A ω)) * reflect (av (A ω)) ∂μ) = 1 := by
  simp_rw [reflect_square]
  have hi : Integrable (fun ω => (4:ℂ) • (av (A ω)*(1-av (A ω)))) μ :=
    h.defect.smul (4:ℂ)
  rw [integral_sub (integrable_const _) hi,integral_smul,ht.idempotence h]
  simp

end Kpz.Profile.UniformColour.Certificate.Square.Cauchy
