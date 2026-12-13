import Kpz.Profile.ScatterGaugeMeshError
import Kpz.Profile.ScatterGaugeTemporalLimit

/-!
# The continuum quadrature for a fixed time cutoff

At fixed cutoff a continuum average of quantum phases converges in
cut variance to the Green approximation of the physical time phase.
The scaled size of the quadrature error tends to zero as 1/N².
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge.Shear
open Scatter Scatter.Cell Cut Contact Contact.Scales Optical

variable {d n m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η N M T u x t k s B : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
  {C : Cutoff} {a : Fin (d-1)} {p : Place}
  {e : Fin m → ℝ} {i : Fin m}

lemma integral_bounded (J : JointRows hS q Q κ) (a : Fin (d-1)) (M : ℝ)
    {g : Place → ℝ} (hg : IntegrableOn g upper) (w : ℝ × Ω) :
    |phaseIntegral J a M g w| ≤ ∫ p in upper, |g p| := by
  rw [phaseIntegral,←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (phaseIntegral_exists J a M hg w).norm hg.abs fun p => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (J.phase_bound _ _)

lemma integral_square (J : JointRows hS q Q κ) (a : Fin (d-1)) (M t : ℝ)
    {g : Place → ℝ} (hm : Measurable g) (hg : IntegrableOn g upper) (k : ℝ) :
    Integrable (fun z => (t*phaseIntegral J a M g (k,z))^2) (κ k) := by
  have h := phaseIntegral_measurable J a M hm
  apply Integrable.of_bound
    (((h.comp (measurable_const.prodMk measurable_id)).const_mul t).pow_const 2).aestronglyMeasurable
    ((|t| *(∫ p in upper, |g p|))^2)
  refine .of_forall fun z => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _),←sq_abs,abs_mul]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (integral_bounded J a M hg (k,z)) (abs_nonneg _)) _

lemma integral_sq_diff {f g : Ω → ℝ} {μ : Measure Ω}
    (hf : Integrable (fun z => f z^2) μ) (hg : Integrable (fun z => g z^2) μ)
    (hm : Measurable f) (hn : Measurable g) : Integrable (fun z => (f z-g z)^2) μ := by
  refine ((hf.add hg).const_mul 2).mono' ((hm.sub hn).pow_const 2).aestronglyMeasurable
    (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  change (f z-g z)^2 ≤ 2*(f z^2+g z^2)
  nlinarith [sq_nonneg (f z+g z)]

lemma mesh_fibre (J : JointRows hS q Q κ)
    (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0)
    (hb : UniformBounds C d B) (a : Fin (d-1))
    (hM : 8 ≤ M) (hd : (d:ℝ) ≤ M) (t T N : ℝ) :
    ∀ᵐ k ∂brillouin, |k| ≤ T/N^2 →
      fibreError κ (signalPhase (fun w => t*phaseIntegral J a M (gridWeight C a M) w))
        (signalPhase (fun w => t*phaseIntegral J a M (unitWeight C d) w)) k ≤
      (reference.real univ)^2*(2304*d*B^2*t^2*M^2*Dk k^2) := by
  have ha := average_kernel (κ := κ) (T := T) (N := N) (meshRow_measurable J C a M t)
    (A := fun k => 2304*d*B^2*t^2*M^2*Dk k^2)
    (measurable_const.mul (Dk_continuous.measurable.pow_const 2))
    (fun p hp => ⟨meshRow_integrable J C a M t p,
      (meshRow_error J hh ht hq hb a hM hd t hp).mono fun _ h _ => h⟩)
  filter_upwards [ha] with k hk hk'
  have hu := hk hk'
  have hl : 4 ≤ M := by linarith
  simp_rw [meshRow_integral J hb a hl] at hu
  have hm : Measurable (gridWeight C a M) := measurable_scaledWeight _ _ _ _ _ _
  have hn : Measurable (unitWeight C d) := shape_measurable C d
  have hi := integral_sq_diff (integral_square J a M t hm (grid_integrable hb a hl) k)
    (integral_square J a M t hn (unit_integrable C d) k)
    (((phaseIntegral_measurable J a M hm).comp measurable_prodMk_left).const_mul _)
    (((phaseIntegral_measurable J a M hn).comp measurable_prodMk_left).const_mul _)
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hi (.of_forall fun z => ?_)).trans hu
  let x := t*phaseIntegral J a M (gridWeight C a M) (k,z)
  let y := t*phaseIntegral J a M (unitWeight C d) (k,z)
  change ‖Angle.unit x-Angle.unit y‖^2 ≤ (x-y)^2
  rw [unit_abel,unit_abel,←sq_abs (x-y)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((Abel.phase_lipschitz (-x) (-y)).trans_eq (by rw [neg_sub_neg,abs_sub_comm])) 2

lemma mesh_limit (J : JointRows hS q Q κ)
    (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0)
    (hb : UniformBounds C d B) (a : Fin (d-1)) (he : 0 < ε) (t : ℝ) :
    PhaseLimit κ atTop id
      (fun N w => t*phaseIntegral J a (N*ε) (gridWeight C a (N*ε)) w)
      (fun N w => t*phaseIntegral J a (N*ε) (unitWeight C d) w) := by
  let H := reference.real univ^2*2304*d*B^2*t^2*ε^2
  refine PhaseLimit.of_zones (A := fun _ N => H/N^2) ?_ ?_
  · exact fun _ _ => tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  intro T hT
  have hm := tendsto_id.atTop_mul_const he
  filter_upwards [eventually_gt_atTop (0:ℝ),hm.eventually_ge_atTop 8,
    hm.eventually_ge_atTop d] with N hn hM hd
  have hu : Measurable (gridWeight C a (N*ε)) := measurable_scaledWeight _ _ _ _ _ _
  have hv : Measurable (unitWeight C d) := shape_measurable C d
  have hf := (phaseIntegral_measurable J a (N*ε) hu).const_mul t
  have hg := (phaseIntegral_measurable J a (N*ε) hv).const_mul t
  have hH : 0 ≤ H := by unfold H;positivity
  refine (fun h : _ ∧ _ => ⟨hf,hg,h.1,h.2⟩) (cutError (signal_unimodular hf)
    (signal_unimodular hg) hT hn (show 0 ≤ H/N^2 by positivity) ?_)
  filter_upwards [mesh_fibre J hh ht hq hb a hM hd t T N] with k hk hk'
  refine (hk hk').trans_eq ?_
  unfold H
  rw [id_eq]
  field_simp

end Kpz.Profile.Gauge.Shear
