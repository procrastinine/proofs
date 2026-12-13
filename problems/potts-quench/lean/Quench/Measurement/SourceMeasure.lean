module

public import Quench.Measurement.SourceAbel

/-!
# A local inverse for arbitrary locally finite spin measures
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Real
namespace Quench.Thermal.Source

variable {x r a b t y u v : ℝ}

open scoped ENNReal

/-- Observed loss in chord time. Integrating the difference first
only probes a compact interval of the source. -/
def data (x : ℝ) (μ : Measure ℝ) (a u : ℝ) :=
  ∫ r, loss x (r-a) u ∂μ

/-- The integrated mass of the pulled-back radial measure. -/
def primitive (μ : Measure ℝ) (a v : ℝ) :=
  ∫ r, ramp v (height (r-a)) ∂μ

def zone (a v : ℝ) := {r | height (r-a) ≤ v}

theorem zone_eq (a : ℝ) (hv : 0 ≤ v) : zone a v = Icc (a-age v) (a+age v) := by
  ext r
  rw [zone,mem_ofPred_eq,← age_le hv,abs_le,mem_Icc]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem loss_continuous_left (hx : 0 < x) (hx' : 2*x < 1) (a u : ℝ) :
    Continuous (fun r => loss x (r-a) u) :=
  (loss_continuous hx hx').comp ((continuous_id'.sub continuous_const).prodMk continuous_const)

variable {μ ν : Measure ℝ}

theorem data_restrict (μ : Measure ℝ) (x a : ℝ) (hu : u ≤ v) :
    data x (μ.restrict (zone a v)) a u = data x μ a u :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hr =>
    loss_zero x (hu.trans (le_of_not_ge hr))

theorem primitive_restrict (μ : Measure ℝ) (a : ℝ) (hu : u ≤ v) :
    primitive (μ.restrict (zone a v)) a u = primitive μ a u :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hr =>
    max_eq_right (sub_nonpos.mpr (hu.trans (le_of_not_ge hr)))

variable [IsFiniteMeasure μ]

theorem data_continuous_finite (hx : 0 < x) (hx' : 2*x < 1) (μ : Measure ℝ)
    [IsFiniteMeasure μ] (a : ℝ) : Continuous (data x μ a) := by
  refine continuous_of_dominated (F := fun u r => loss x (r-a) u)
    (fun u => (loss_continuous_left hx hx' _ _).aestronglyMeasurable) ?_
    (integrable_const (pointProfile x (0,0)))
    (.of_forall fun _ => loss_continuous_right hx hx' _)
  intro u
  exact .of_forall fun r => by
    rw [norm_of_nonneg (loss_nonneg hx hx' _ _)]
    exact loss_bound hx hx' _ _

theorem recover_finite (hx : 0 < x) (hx' : 2*x < 1) (hv : 0 < v) (a : ℝ) :
    recover x (data x μ a) v = primitive μ a v := by
  let F := fun u r => weightDeriv x v u * loss x (r-a) u
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hv.le).mp (weight_integrable hx hv)
  have hm : Measurable (Function.uncurry F) := by
    have hh := (loss_continuous hx hx').comp
      (show Continuous (fun p : ℝ × ℝ => (p.2-a,p.1)) by fun_prop)
    exact ((show Measurable (weightDeriv x v) by
      unfold weightDeriv slope weight speed;fun_prop).comp measurable_fst).mul hh.measurable
  have hf : Integrable (Function.uncurry F) ((volume.restrict (Ioc 0 v)).prod μ) := by
    refine (hi.abs.mul_prod (integrable_const (pointProfile x (0,0)))).mono'
      hm.aestronglyMeasurable (.of_forall fun p => ?_)
    dsimp only [Function.uncurry,F]
    rw [norm_mul,Real.norm_eq_abs,norm_of_nonneg (loss_nonneg hx hx' _ _)]
    exact mul_le_mul_of_nonneg_left (loss_bound hx hx' _ _) (abs_nonneg _)
  have he := integral_integral_swap (f := F) hf
  simp only [F,integral_const_mul] at he
  unfold data
  rw [recover,intervalIntegral.integral_of_le hv.le,he,← integral_const_mul,primitive]
  refine integral_congr_ae (.of_forall fun r => ?_)
  have hh := recover_point hx hx' hv (r-a)
  rwa [recover,intervalIntegral.integral_of_le hv.le] at hh

section General
variable (m : Measure ℝ) [IsLocallyFiniteMeasure m]

theorem zone_finite (a : ℝ) (hv : 0 ≤ v) : IsFiniteMeasure (m.restrict (zone a v)) := by
  rw [isFiniteMeasure_restrict,zone_eq a hv]
  exact isCompact_Icc.measure_lt_top.ne

theorem data_continuous (hx : 0 < x) (hx' : 2*x < 1) (a : ℝ) : Continuous (data x m a) := by
  refine continuous_iff_continuousAt.mpr fun u => ?_
  let v := max u 0 + 1
  let : IsFiniteMeasure (m.restrict (zone a v)) := zone_finite m a (by unfold v;positivity)
  refine (data_continuous_finite hx hx' (m.restrict (zone a v)) a).continuousAt.congr ?_
  filter_upwards [gt_mem_nhds (show u < v from (le_max_left _ _).trans_lt (lt_add_one _))]
    with t ht
  exact data_restrict _ _ _ ht.le

theorem recover_measure (hx : 0 < x) (hx' : 2*x < 1) (hv : 0 < v) (a : ℝ) :
    recover x (data x m a) v = primitive m a v := by
  let : IsFiniteMeasure (m.restrict (zone a v)) := zone_finite m a hv.le
  rw [← primitive_restrict m a (le_refl v),← recover_finite hx hx' hv,recover,recover]
  refine congrArg (_ * ·) (intervalIntegral.integral_congr ?_)
  rw [uIcc_of_le hv.le]
  intro t ht
  dsimp only
  rw [data_restrict _ _ _ ht.2]

/-- A signed source is represented by a difference of two positive
locally finite measures. This avoids any integrability assumption
on the long-range tails of the source. -/
theorem recover_signed (n : Measure ℝ) [IsLocallyFiniteMeasure n]
    (hx : 0 < x) (hx' : 2*x < 1) (hv : 0 < v) (a : ℝ) :
    recover x (fun u => data x m a u - data x n a u) v =
      primitive m a v - primitive n a v := by
  rw [← recover_measure m hx hx' hv,← recover_measure n hx hx' hv,recover,recover,recover,← mul_sub,
    ← intervalIntegral.integral_sub
      ((weight_integrable hx hv).mul_continuousOn (data_continuous m hx hx' a).continuousOn)
      ((weight_integrable hx hv).mul_continuousOn (data_continuous n hx hx' a).continuousOn)]
  simp only [mul_sub]
end General

end Quench.Thermal.Source
end
