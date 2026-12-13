import Kpz.Profile.ScatterGaugeTimeLaw

/-!
# Signed quantum marks and their exact exponent

An unsheared signed mark determines the orientation of one time row.
Its height is unchanged by transport. The two real coordinates of
the exponential formula are the signed phase and the unsigned loss.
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

def selectedRow (e : Fin m → ℝ) (N s : ℝ) (x : Point d m) : Contact.Mark d :=
  timeMark x.1.2 (N*e x.1.1) (move (s*e x.1.1) x.2)

def positiveMarks (C : Cutoff) (d : ℕ) (e : Fin m → ℝ) :=
  {x : Point d m | 0 ≤ source C d (e x.1.1) x.2}

open scoped Classical in
def oneFactor (J : JointRows hS q Q κ) (C : Cutoff) (e : Fin m → ℝ)
    (N s : ℝ) (w : ℝ × Ω) (x : Point d m) :=
  let r := selectedRow e N s x
  if x ∈ positiveMarks C d e then J.F w r.1 r.2 else conj (J.F w r.1 r.2)

lemma selected_measurable (d : ℕ) [NeZero d] (e : Fin m → ℝ) (N s : ℝ) :
    Measurable (selectedRow (d := d) e N s) :=
  measurable_from_prod_countable_right fun j =>
    (measurable_timeMark j.2 (N*e j.1)).comp (move_measurable (s*e j.1))

lemma positive_measurable (C : Cutoff) (d : ℕ) [NeZero d] (e : Fin m → ℝ) :
    MeasurableSet (positiveMarks C d e) :=
  measurableSet_le measurable_const (measurable_from_prod_countable_right
    fun j => source_measurable C d (e j.1))

lemma factor_measurable (J : JointRows hS q Q κ) (C : Cutoff) (e : Fin m → ℝ) (N s : ℝ) :
    Measurable (Function.uncurry (oneFactor J C e N s)) := by
  have h : Measurable (fun y : (ℝ × Ω) × Point d m =>
    J.F y.1 (selectedRow e N s y.2).1 (selectedRow e N s y.2).2) :=
    J.measurable.comp
      (measurable_fst.prodMk ((selected_measurable d e N s).comp measurable_snd))
  exact Measurable.ite (measurable_snd (positive_measurable C d e)) h
    (Complex.continuous_conj.measurable.comp h)

lemma factor_unit (J : JointRows hS q Q κ) (C : Cutoff) (e : Fin m → ℝ)
    (N s : ℝ) (w : ℝ × Ω) (x : Point d m) : ‖oneFactor J C e N s w x‖ = 1 := by
  simp only [oneFactor]
  split <;> simp [J.unit]

lemma factor_loss (J : JointRows hS q Q κ) (C : Cutoff) (e : Fin m → ℝ)
    (N s : ℝ) (w : ℝ × Ω) (x : Point d m) :
    1-(oneFactor J C e N s w x).re = J.loss w (selectedRow e N s x) := by
  simp only [oneFactor,JointRows.loss]
  split <;> simp

lemma factor_phase (J : JointRows hS q Q κ) (C : Cutoff) (e : Fin m → ℝ)
    (N s : ℝ) (w : ℝ × Ω) (i : Fin m) (a : Fin (d-1)) (p : Place) :
    |source C d (e i) p| *(oneFactor J C e N s w ((i,a),p)).im =
    source C d (e i) p * J.phase w (timeMark a (N*e i) (move (s*e i) p)) := by
  by_cases h : ((i,a),p) ∈ positiveMarks C d e
  · simp only [oneFactor,ite_eq_left h,selectedRow,JointRows.phase,
      abs_of_nonneg (show 0 ≤ source C d (e i) p from h)]
  simp only [oneFactor,ite_eq_right h,selectedRow,JointRows.phase,
    abs_of_neg (not_le.mp (show ¬0 ≤ source C d (e i) p from h)),Complex.conj_im,neg_mul_neg]

variable [NeZero (d-1)] [NeZero m]

def ensemble (C : Cutoff) (d : ℕ) [NeZero d] [NeZero (d-1)] (f : Family e η) :=
  sampleLaw (timeLaw C d f).mass ((timeLaw C d f).normalize : Measure (Point d m))

instance (C : Cutoff) (d : ℕ) [NeZero d] [NeZero (d-1)] (f : Family e η) :
    IsProbabilityMeasure (ensemble C d f) := by unfold ensemble;infer_instance

private lemma fixed_mark {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {g : Y → Z → ℂ} (hg : Measurable (Function.uncurry g)) (y : Y) :
    Measurable (g y) := hg.comp measurable_prodMk_left

lemma factor_integrable (J : JointRows hS q Q κ) (C : Cutoff) (f : Family e η)
    (N s : ℝ) (w : ℝ × Ω) : Integrable (oneFactor J C e N s w)
    ((timeLaw C d f).normalize:Measure (Point d m)) :=
  (integrable_const (1:ℝ)).mono'
    (fixed_mark (factor_measurable J C e N s) w).aestronglyMeasurable
    (.of_forall fun x => (factor_unit J C e N s w x).le)

set_option maxHeartbeats 550000 in
theorem imaginary (J : JointRows hS q Q κ) (C : Cutoff) (f : Family e η)
    (N s : ℝ) (w : ℝ × Ω) :
    let ρ := timeLaw C d f
    (ρ.mass:ℝ)*(∫ x, oneFactor J C e N s w x ∂(ρ.normalize:Measure (Point d m))).im =
      movingTime J C e N s w := by
  intro ρ
  have hm : Measurable (oneFactor J C e N s w) :=
    fixed_mark (factor_measurable J C e N s) w
  have he := timeLaw_integral C d f (g := fun x => (oneFactor J C e N s w x).im) hm.im
    (L := 1) (fun x => (Complex.abs_im_le_norm _).trans_eq (factor_unit J C e N s w x))
  have hi : Integrable (oneFactor J C e N s w) (ρ.normalize : Measure (Point d m)) :=
    factor_integrable J C f N s w
  have h₁ : (∫ x, oneFactor J C e N s w x ∂(ρ.normalize:Measure (Point d m))).im =
      ∫ x, (oneFactor J C e N s w x).im ∂(ρ.normalize:Measure (Point d m)) :=
    (integral_im hi).symm
  rw [h₁]
  refine he.trans ?_
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
    congrArg (·/((m:ℝ)*e i^3)) (integral_congr_ae
      (.of_forall fun p => factor_phase J C e N s w i a p))

end Kpz.Profile.Gauge.Shear
