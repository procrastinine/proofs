module

public import Kpz.Profile.WaveSquareJetMoments
public import Kpz.Profile.WaveSquareDirection

/-!
# Contraction of a single jet with a trace

The fresh jet has the covariance of a traceless skew-Hermitian matrix.
Contracting the entries before taking norms leaves a gain of two
powers of the colour count on the variance of the normalized trace.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix
open scoped ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Disk.Table

variable {n : ℕ} {μ : Measure (Edge n)} [IsProbabilityMeasure μ]
  (h : IncrementLaw μ)

namespace IncrementLaw

include h

lemma trace_moments (D : Operator n) :
    PolynomialMoments μ (fun X => trace (D * jet X)) := by
  simp only [trace,diag_apply,Matrix.mul_apply]
  exact PolynomialMoments.sum Finset.univ fun i => PolynomialMoments.sum Finset.univ fun j =>
    (PolynomialMoments.constant _ (D i j)).mul (jet_moments h.ready h.size_bound j i)

omit [IsProbabilityMeasure μ] in
lemma trace_entry (D : Operator n) (i j : Fin n) :
    (∫ X, jet X i j * trace (D * jet X) ∂μ) =
      (n:ℂ)⁻¹^2 * (1:MatrixAt n) i j * trace D - (n:ℂ)⁻¹ * D i j := by
  have hi (k l : Fin n) : Integrable
      (fun X => D k l * (jet X i j * jet X l k)) μ :=
    ((jet_moments h.ready h.size_bound i j).mul
      (jet_moments h.ready h.size_bound l k)).integrable.const_mul _
  simp only [trace,diag_apply,Matrix.mul_apply,Finset.mul_sum,
    show ∀ X k l, jet X i j * (D k l * jet X l k) =
      D k l * (jet X i j * jet X l k) from fun _ _ _ => mul_left_comm _ _ _]
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun l _ => hi k l)]
  simp_rw [integral_finsetSum _ (fun l _ => hi _ l),integral_const_mul,h.covariance]
  simp only [mul_sub,Finset.sum_sub_distrib,Matrix.one_apply,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    split <;> ring
  ring

lemma trace_pair (D E : Operator n) :
    (∫ X, trace (D * jet X) * trace (E * jet X) ∂μ) =
      (n:ℂ)⁻¹^2 * trace D * trace E - (n:ℂ)⁻¹ * trace (D * E) := by
  have hi (i j : Fin n) : Integrable
      (fun X => D i j * (jet X j i * trace (E * jet X))) μ :=
    ((jet_moments h.ready h.size_bound j i).mul (h.trace_moments E)).integrable.const_mul _
  have hs (X : Edge n) : trace (D * jet X) * trace (E * jet X) =
      ∑ i, ∑ j, D i j * (jet X j i * trace (E * jet X)) := by
    simp only [trace,diag_apply,Matrix.mul_apply,Finset.sum_mul,mul_assoc]
  simp_rw [hs]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j),integral_const_mul,h.trace_entry]
  simp only [mul_sub,Finset.sum_sub_distrib,Matrix.one_apply,mul_ite,mul_one,mul_zero,
    ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  congr 1
  · rw [show trace D = ∑ i, D i i from rfl,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [trace,Finset.mul_sum]
  simp only [diag_apply,Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma variance_identity (D : Operator n) :
    (∫ X, ‖normalized (D * jet X)‖^2 ∂μ) =
      (n:ℝ)⁻¹^2 * (Square.direction D - ‖normalized D‖^2) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have he : (∫ X, (↑(‖normalized (D * jet X)‖^2):ℂ) ∂μ) =
      -(n:ℂ)⁻¹^2 * ∫ X, trace (D * jet X) * trace (star D * jet X) ∂μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [h.ready] with X hX
    rw [Complex.ofReal_pow,← Complex.mul_conj',normalized,map_mul,map_inv₀,map_natCast,
      Matrix.star_eq_conjTranspose,← Complex.star_def,← trace_conjTranspose,
      conjTranspose_mul,hX.skew,neg_mul,trace_neg,trace_mul_comm (jet X)]
    ring
  rw [he,h.trace_pair,trace_mul_comm D,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_sub,direction_eq,
    Complex.ofReal_pow,← Complex.mul_conj',normalized,normalized,map_mul,map_inv₀,map_natCast,
    Matrix.star_eq_conjTranspose,trace_conjTranspose,Complex.star_def]
  ring

end IncrementLaw

end Kpz.Profile.UniformColour.Certificate.Square.Disk.Table
