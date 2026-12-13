module

public import Kpz.Profile.WaveSquareMixture
public import Kpz.Profile.WaveSquareDelete

/-!
# The distance represented by an inverse Gram entry

An inverse of a singular matrix is defined to be zero. Positivity of
the distance will therefore certify full column rank at the next step.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped ComplexOrder

namespace Kpz.Profile.UniformColour.Certificate.Square

theorem BetaLaw.positive_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : Ω → ℝ} {a D : ℕ} (h : BetaLaw μ Z a D) :
    ∀ᵐ x ∂μ, 0 < Z x := by
  rcases h.size.eq_or_lt with he|hd
  · filter_upwards [h.full he] with x hx
    rw [hx]
    exact zero_lt_one
  apply (ae_map_iff h.measurable.aemeasurable measurableSet_Ioi).mp
  have hm : Measurable (betaPDF a ((D:ℝ)-a)) := (measurable_betaPDFReal _ _).ennreal_ofReal
  rw [h.distribution hd,betaMeasure,ae_withDensity_iff hm]
  filter_upwards with x
  exact fun hx => lt_of_not_ge fun he => hx (betaPDF_eq_zero_of_nonpos he)

namespace Rotation

variable {n k : ℕ}

def gramValue (A : Matrix (Fin n) (Fin k) ℂ) (i : Fin k) : ℝ :=
  (((Aᴴ*A)⁻¹ i i).re)⁻¹

lemma gram_positive {A : Matrix (Fin n) (Fin k) ℂ} {i : Fin k}
    (hz : 0 < gramValue A i) : (Aᴴ*A).PosDef := by
  apply (posSemidef_conjTranspose_mul_self A).posDef_iff_det_ne_zero.mpr
  intro h
  have he : ¬IsUnit (Aᴴ*A).det := by rw [h]; exact not_isUnit_zero
  simp [gramValue,nonsing_inv_apply_not_isUnit _ he] at hz

lemma gram_measurable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {A : Ω → Matrix (Fin n) (Fin k) ℂ} (ha : Continuous A)
    (i : Fin k) : Measurable (fun x => gramValue (A x) i) := by
  have hc : Continuous (fun x => (A x)ᴴ * A x) := ha.matrix_conjTranspose.matrix_mul ha
  have hm : Continuous (fun x => ((A x)ᴴ * A x).adjugate i i) :=
    (continuous_apply i).comp ((continuous_apply i).comp hc.matrix_adjugate)
  simp only [gramValue,Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact (Complex.continuous_re.measurable.comp
    (hc.matrix_det.measurable.inv.mul hm.measurable)).inv

end Rotation

end Kpz.Profile.UniformColour.Certificate.Square
