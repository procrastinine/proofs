module

public import Kpz.Profile.WaveSquareJetEdge
public import Kpz.Profile.WaveSquareLead

/-!
# Integrability of the two coefficients

The law of a single short edge will only be used through its first
two coefficients and the disk bound on the remainder. Both coefficients
inherit all polynomial moments from that bound.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric Matrix
open scoped Matrix.Norms.Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Disk.Table

open AnalyticSample

variable {n : ℕ} {μ : Measure (Edge n)}

lemma ready_closed : IsClosed {B : Edge n | Ready B} := by
  have he : {B : Edge n | Ready B} = {B | Special (value B)} ∩ {B | value B 0 = 1} :=
    Set.ext fun _ => ⟨fun h => ⟨h.special,h.start⟩,fun h => ⟨h.1,h.2⟩⟩
  rw [he]
  exact admissible.inter (isClosed_eq (fixed_value _) continuous_const)

lemma view_sample (h : ∀ᵐ B ∂μ, Ready B) (hm : PolynomialMoments μ (size 0))
    (b : Bool) (i j : Fin n) :
    AnalyticSample μ (fun z B => view b B z i j) 0 5 := by
  refine ⟨?_,h.mono fun _ hB => (hB.view_regular b i j).differentiableOn,
    ⟨_,hm.integrable,.of_forall fun B z hz => view_size b B i j z (mem_ball_zero_iff.mp hz).le⟩⟩
  intro z _
  cases b
  · exact ((fixed_value z).matrix_elem i j).aestronglyMeasurable
  exact ((fixed_value (conj z)).matrix_conjTranspose.matrix_elem i j).aestronglyMeasurable

lemma jet_moments (h : ∀ᵐ B ∂μ, Ready B) (hm : PolynomialMoments μ (size 0)) (i j : Fin n) :
    PolynomialMoments μ (fun B => jet B i j) := by
  have hs := view_sample h hm false i j
  have hv : AEStronglyMeasurable (fun B => jet B i j) μ :=
    (hs.slope_measurable (mem_ball_self (by norm_num))).neg
  exact hm.mono hv (h.mono fun B hB => (hB.jet_bound i j).trans (Real.le_norm_self _))

lemma bend_moments (h : ∀ᵐ B ∂μ, Ready B) (hm : PolynomialMoments μ (size 0))
    (b : Bool) (i j : Fin n) : PolynomialMoments μ (fun B => bend b B i j) := by
  have hs := view_sample h hm b i j
  have hv : AEStronglyMeasurable (fun B => bend b B i j) μ :=
    by
      simp only [bend,Matrix.of_apply,Increments.coeff,div_eq_mul_inv]
      exact ((hs.slope_sample (by norm_num : (1:ℝ)<5)).slope_measurable
        (mem_ball_self zero_lt_one)).mul (aestronglyMeasurable_const (b:=(2:ℂ)⁻¹))
  exact hm.mono hv (h.mono fun B hB => (hB.bend_bound _ i j).trans (Real.le_norm_self _))

structure IncrementLaw (μ : Measure (Edge n)) : Prop where
  ready : ∀ᵐ B ∂μ, Ready B
  size_bound : PolynomialMoments μ (size 0)
  centered : ∀ i j, (∫ B, jet B i j ∂μ) = 0
  covariance : ∀ i j k l, (∫ B, jet B i j * jet B k l ∂μ) =
    ((n:ℂ)⁻¹)^2 * (1:MatrixAt n) i j * (1:MatrixAt n) k l -
      (n:ℂ)⁻¹ * (1:MatrixAt n) i l * (1:MatrixAt n) k j
  drift : ∀ i j, (∫ B, bend false B i j ∂μ) =
    -Square.Cauchy.half n * (1:MatrixAt n) i j

lemma IncrementLaw.both (h : IncrementLaw μ) (b : Bool) (i j : Fin n) :
    (∫ B, bend b B i j ∂μ) = -Square.Cauchy.half n * (1:MatrixAt n) i j := by
  cases b
  · exact h.drift _ _
  have he : (fun B => bend true B i j) =ᵐ[μ] (fun B => conj (bend false B j i)) :=
    h.ready.mono fun B hB => congrArg (fun D : MatrixAt n => D i j) hB.bend_dual
  rw [integral_congr_ae he,integral_conj,h.drift]
  by_cases hij : i = j <;> simp [Square.Cauchy.half,Square.Cauchy.weight,Matrix.one_apply,hij,eq_comm,map_ofNat]

end Kpz.Profile.UniformColour.Certificate.Square.Disk.Table
