import Kpz.Profile.ScatterGaugeTemporalMesh

/-!
# Conditional variance of the width discretization

The conditional loss of a row is quadratic in momentum and in
rapidity. The two powers of rapidity are paid by the density error,
so the resulting estimate is uniform over the full half-plane.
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

def meshRow (J : JointRows hS q Q κ) (C : Cutoff) (a : Fin (d-1)) (M t : ℝ)
    (p : Place) (w : ℝ × Ω) :=
  (meshCoef C a M t p : ℂ) *
    (J.F w (timeMark a M p).1 (timeMark a M p).2-1)

lemma meshRow_measurable (J : JointRows hS q Q κ) (C : Cutoff) (a : Fin (d-1)) (M t : ℝ) :
    Measurable (Function.uncurry (meshRow J C a M t)) :=
  (Complex.measurable_ofReal.comp ((mesh_measurable C a M t).comp measurable_fst)).mul
    ((J.measurable.comp (measurable_snd.prodMk
      ((measurable_timeMark a M).comp measurable_fst))).sub measurable_const)

lemma meshRow_sq (J : JointRows hS q Q κ) (C : Cutoff) (a : Fin (d-1)) (M t : ℝ)
    (p : Place) (w : ℝ × Ω) :
    ‖meshRow J C a M t p w‖^2 =
      2*meshCoef C a M t p^2 * J.loss w (timeMark a M p) := by
  rw [meshRow,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,J.unit]
  simp [JointRows.loss]
  ring

lemma meshRow_integrable (J : JointRows hS q Q κ) (C : Cutoff) (a : Fin (d-1))
    (M t : ℝ) (p : Place) (k : ℝ) :
    Integrable (fun z => ‖meshRow J C a M t p (k,z)‖^2) (κ k) := by
  simp_rw [meshRow_sq]
  have hi : Integrable (fun z => J.loss (k,z) (timeMark a M p)) (κ k) :=
    Integrable.of_bound ((J.measurable_loss_at k).comp measurable_prodMk_right).aestronglyMeasurable 2
      (.of_forall fun z => by rw [Real.norm_eq_abs];exact J.loss_bound _ _)
  exact hi.const_mul _

theorem meshRow_error (J : JointRows hS q Q κ)
    (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0)
    (hb : UniformBounds C d B) (a : Fin (d-1))
    (hM : 8 ≤ M) (hd : (d:ℝ) ≤ M) (t : ℝ) (hp : p ∈ zone) :
    ∀ᵐ k ∂brillouin, (∫ z, ‖meshRow J C a M t p (k,z)‖^2 ∂κ k) ≤
      2304*d*B^2*t^2*M^2*Dk k^2 := by
  filter_upwards [J.row_loss hh ht hq (timeMark a M p).1 (timeMark a M p).2] with k hk
  simp_rw [meshRow_sq,integral_const_mul]
  have hM' : 0 < M := by linarith
  have h₁ := pow_le_pow_left₀ (show 0 ≤ |meshCoef C a M t p| *(1+|p.2|) by positivity)
    (mesh_bound hb a (by linarith) t p) 2
  simp only [mul_pow,sq_abs] at h₁
  refine (mul_le_mul_of_nonneg_left
    (hk.trans (time_loss a hp hM hd k)) (show 0 ≤ 2*meshCoef C a M t p^2 by positivity)).trans ?_
  convert mul_le_mul_of_nonneg_right h₁
    (show 0 ≤ 144*d*M^4*Dk k^2 by positivity) using 1
  · ring
  field_simp
  ring

theorem meshRow_integral (J : JointRows hS q Q κ) (hb : UniformBounds C d B)
    (a : Fin (d-1)) (hM : 4 ≤ M) (t : ℝ) (w : ℝ × Ω) :
    (∫ p, (meshRow J C a M t p w).im ∂reference) =
      t*phaseIntegral J a M (gridWeight C a M) w -
      t*phaseIntegral J a M (unitWeight C d) w := by
  rw [reference_integral,phaseIntegral,phaseIntegral,←mul_sub,←integral_sub
    (phaseIntegral_exists J a M (grid_integrable hb a hM) w)
    (phaseIntegral_exists J a M (unit_integrable C d) w),←integral_const_mul,
    ←integral_indicator measurable_upper]
  apply integral_congr_ae
  filter_upwards with p
  by_cases hp : p ∈ zone
  · rw [slabTail,indicator_of_mem (show p.1 ∈ Icc (1/4:ℝ) 4 from hp),one_mul,
      indicator_of_mem (zone_upper hp),meshRow,Complex.im_ofReal_mul,Complex.sub_im,
      Complex.one_im,sub_zero,meshCoef,tail,JointRows.phase]
    field_simp
  have hz : gridWeight C a M p = 0 := not_ne_iff.mp (mt (grid_zone hM) hp)
  have hu : unitWeight C d p = 0 := not_ne_iff.mp (mt shape_zero hp)
  rw [slabTail,indicator_of_notMem (show p.1 ∉ Icc (1/4:ℝ) 4 from hp),zero_mul,zero_mul]
  by_cases hy : p ∈ upper <;> simp [hy,hz,hu]

end Kpz.Profile.Gauge.Shear
