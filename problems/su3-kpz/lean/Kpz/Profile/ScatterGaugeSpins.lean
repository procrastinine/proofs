import Kpz.Profile.ScatterGaugeSuffix
import Kpz.Profile.ScatterGaugeSlice

/-!
# Centred matrix spins

The mean of a plane under any invariant law commutes with the whole
matrix algebra. We may therefore centre each spin separately without
altering the commutators in its equation of motion.
-/

noncomputable section
set_option linter.unusedSectionVars false
open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator
namespace Kpz.Profile.Gauge
open Scatter

variable {d ι : Type} [Fintype d] [DecidableEq d] [Nonempty d] [DecidableEq ι] [Fintype ι]
  (ρ : Measure (Plane d)) [IsProbabilityMeasure ρ]

def meanPlane := ∫ p, p.val ∂ρ

lemma meanPlane_bound : ‖meanPlane ρ‖ ≤ 1 := by
  have h (p : Plane d) : ‖p.val‖ ≤ 1 := IsStarProjection.norm_le _ p.property
  simpa [meanPlane] using norm_integral_le_of_norm_le_const (μ := ρ) (f := fun p => p.val)
    (Filter.Eventually.of_forall h)

lemma meanPlane_unitary (hi : ∀ U, MeasurePreserving (rotatePlane U) ρ ρ)
    (u : unitaryGroup d ℂ) : meanPlane ρ * u.val = u.val * meanPlane ρ := by
  have hin : Integrable (fun p : Plane d => p.val) ρ :=
    Coherent.integrable_cont continuous_subtype_val
  have hc : Continuous fun p : Plane d => p.val * u.val :=
    continuous_subtype_val.mul continuous_const
  unfold meanPlane
  rw [← integral_mul_const_of_integrable hin,← integral_const_mul_of_integrable hin]
  have h := integral_map (μ := ρ) (hi u).measurable.aemeasurable hc.aestronglyMeasurable
  rw [(hi u).map_eq] at h
  refine h.trans (integral_congr_ae (Filter.Eventually.of_forall fun p => ?_))
  have hu : u.valᴴ * u.val = 1 := UnitaryGroup.star_mul_self u
  change u.val * p.val * u.valᴴ * u.val = _
  rw [Matrix.mul_assoc,hu,Matrix.mul_one]

lemma meanPlane_commute (hi : ∀ U, MeasurePreserving (rotatePlane U) ρ ρ)
    (A : Matrix d d ℂ) : meanPlane ρ * A = A * meanPlane ρ := by
  obtain ⟨u,c,hu,_⟩ := CStarAlgebra.exists_sum_four_unitary A
  rw [hu,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.mul_smul,Matrix.smul_mul,meanPlane_unitary ρ hi (u i)]

def spin (a : RowLabel) (p : Plane d) :=
  a.r • (Complex.I • (p.val - meanPlane ρ))

lemma spin_continuous (a : RowLabel) : Continuous (spin ρ a) := by
  unfold spin
  fun_prop

lemma spin_mean (a : RowLabel) : ∫ p, spin ρ a p ∂ρ = 0 := by
  have hi : Integrable (fun p : Plane d => p.val) ρ :=
    Coherent.integrable_cont continuous_subtype_val
  unfold spin
  rw [integral_smul,integral_smul,integral_sub hi (integrable_const _),
    integral_const,probReal_univ,one_smul]
  simp [meanPlane]

lemma spin_bound (a : RowLabel) (p : Plane d) : ‖spin ρ a p‖ ≤ 2*a.r := by
  rw [spin,norm_smul,norm_smul,Complex.norm_I,one_mul,Real.norm_of_nonneg a.positive.le,mul_comm]
  exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (by
    linarith [IsStarProjection.norm_le _ p.property,meanPlane_bound ρ])) a.positive.le

lemma skew_eq (a : RowLabel) (p : Plane d) :
    skew a p = spin ρ a p + a.r • (Complex.I • meanPlane ρ) := by
  rw [skew,spin,←smul_add,←smul_add,sub_add_cancel,← Complex.coe_smul,smul_smul,mul_comm]

lemma turn_spin (hi : ∀ U, MeasurePreserving (rotatePlane U) ρ ρ)
    (a : RowLabel) (p : Plane d) (H : Matrix d d ℂ) :
    turn (spin ρ a p) H = a.r • (Complex.I • turn p.val H) := by
  rw [spin,turn_smul,turn,turn,Matrix.smul_mul,Matrix.mul_smul,Matrix.sub_mul,Matrix.mul_sub,
    meanPlane_commute ρ hi,←smul_sub,sub_sub_sub_cancel_right]

lemma turn_skew (hi : ∀ U, MeasurePreserving (rotatePlane U) ρ ρ)
    (a : RowLabel) (p : Plane d) (H : Matrix d d ℂ) :
    turn H (skew a p) = turn H (spin ρ a p) := by
  rw [skew_eq ρ,turn_add_right,turn_smul_right,turn,turn,
    Matrix.smul_mul,Matrix.mul_smul,meanPlane_commute ρ hi,sub_self,smul_zero,add_zero]

variable {ρ} {ν : ι → Measure (Plane d)} [∀ i, IsProbabilityMeasure (ν i)]
  {Ω κ : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Y : Ω → ι → Plane d}

lemma spin_independent (hy : MeasurePreserving Y μ (Measure.pi ν)) :
    iIndepFun (fun i z => Y z i) μ := by
  have he (i : ι) : MeasurePreserving (fun z => Y z i) μ (ν i) :=
    (measurePreserving_eval ν i).comp hy
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (he i).measurable.aemeasurable)]
  simp_rw [hy.map_eq,fun i => (he i).map_eq]

theorem spin_law (hy : MeasurePreserving Y μ (Measure.pi ν))
    {g : κ → ι} (hg : Function.Injective g) (a : ι → RowLabel) {R : ℝ} {b : κ → ℝ} (hr : 0 < R)
    (hb : ∀ i, 2*(a (g i)).r ≤ R*b i) :
    Spins μ (fun i z => R⁻¹ • spin (ν (g i)) (a (g i)) (Y z (g i))) b := by
  have he (i : κ) : MeasurePreserving (fun z => Y z (g i)) μ (ν (g i)) :=
    (measurePreserving_eval ν (g i)).comp hy
  have hc (i : κ) := spin_continuous (ν (g i)) (a (g i))
  refine ⟨fun i => ((hc i).measurable.comp (he i).measurable).const_smul R⁻¹,
    fun i => ?_,fun i z => ?_,?_⟩
  · rw [integral_smul,← integral_map (he i).measurable.aemeasurable
      (hc i).aestronglyMeasurable,(he i).map_eq,spin_mean,smul_zero]
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hr]
    exact (spin_bound _ _ _).trans (hb i)
  exact ((spin_independent hy).precomp hg).comp
    (fun i p => R⁻¹ • spin (ν (g i)) (a (g i)) p)
    (fun i => (hc i).measurable.const_smul R⁻¹)

end Kpz.Profile.Gauge
