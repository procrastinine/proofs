module

public import Kpz.Profile.WaveSquareProbe
public import Kpz.Profile.WaveSquareDual
public import Mathlib.Probability.IdentDistrib

/-!
# Tests on the Haar model of a projection

Test the largest singular value and its inverse on the concrete rotation
group. If only their marginal distributions are known on a larger sample
space, the moment estimates transfer unchanged.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Square

lemma Control.with_law {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} {g : Ω → ℝ} {f : Ξ → ℝ}
    {p : ℕ} {R : ℝ} (h : Control ν p f R) (he : IdentDistrib g f μ ν) :
    Control μ p g R :=
  ⟨he.memLp_iff.mpr h.finite,(congrArg ENNReal.toReal (he.eLpNorm_eq p)).trans_le h.bound⟩

namespace Rotation

variable {n p d : ℕ}

lemma dual_norm {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {A : Ω → Matrix (Fin n) (Fin p) ℂ} (h : Continuous A) :
    Measurable (fun x => ‖dual (A x)‖) := by
  have hc : Continuous (fun x => (A x)ᴴ * A x) := h.matrix_conjTranspose.matrix_mul h
  simp only [dual,Matrix.inv_def,Ring.inverse_eq_inv,Matrix.mul_smul,norm_smul]
  exact hc.matrix_det.measurable.inv.norm.mul
    (h.matrix_mul hc.matrix_adjugate).norm.measurable

variable (W : Matrix (Fin d) (Fin n) ℂ) (V : Matrix (Fin d) (Fin p) ℂ)

theorem direct_probe (hn : 0 < n) (i : Fin p) :
    Probe (haar d) (haar p) p (fun G => ‖overlap W V G‖)
      (fun G => score (overlap W V G) i) := by
  refine ⟨(continuous_overlap W V).norm.aestronglyMeasurable,?_,
    fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _,
    _,column i,Filter.Eventually.of_forall fun G =>
      ⟨n,overlap W V G,hn,rfl,Filter.Eventually.of_forall fun _ => rfl⟩⟩
  apply Continuous.measurable
  unfold Function.uncurry score overlap Matrix.col Matrix.mulVec dotProduct
  fun_prop

theorem inverse_probe (hn : 0 < n) (i : Fin p) :
    Probe (haar d) (haar p) p (fun G => ‖dual (overlap W V G)‖)
      (fun G => score (dual (overlap W V G)) i) := by
  refine ⟨(dual_norm (continuous_overlap W V)).aestronglyMeasurable,?_,
    fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _,
    _,column i,Filter.Eventually.of_forall fun G =>
      ⟨n,dual (overlap W V G),hn,rfl,Filter.Eventually.of_forall fun _ => rfl⟩⟩
  change Measurable (fun z : Group d × Group p =>
    score (dual (overlap W V z.1)) i z.2)
  simp only [dual_score]
  apply Measurable.inv
  exact gram_measurable (((continuous_overlap W V).comp continuous_fst).matrix_mul
    (continuous_subtype_val.comp continuous_snd)) i

end Rotation

end Kpz.Profile.UniformColour.Certificate.Square
