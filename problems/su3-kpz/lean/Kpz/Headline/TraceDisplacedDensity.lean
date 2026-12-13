import Kpz.Headline.TraceDisplacedRaw

/-!
# Translating the density instead of the spectral multiplier

The observable row includes a discrete height and width together with
a real rapidity. Since the integration in rapidity is Lebesgue, a shift
of the test field can also be written as the opposite shift of its
density. The change of variables works without integrability assumptions.
-/

noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory

namespace Kpz.Headline.Static.Correlation

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.LaxFamily

variable {Y : Type*} [MeasurableSpace Y] {d : ℕ} [NeZero d]
  {Q q : Matrix (Fin d) (Fin d) ℂ} {κ : Kernel ℝ Y}
  {n : ℕ} {S : Setting n d} {hS : IsDefiningSU S}

omit [NeZero d] in
lemma row_slide (d : ℕ) (s : ℝ) :
    MeasurePreserving (fun z => (z.1,z.2+s)) (rowMeasure d) (rowMeasure d) :=
  (MeasurePreserving.id Measure.count).prod (measurePreserving_add_right volume s)

omit [NeZero d] in
lemma shift_density (f g : RowIndex d × ℝ → ℝ) (s : ℝ) :
    (∫ z, f z * g (z.1,z.2+s) ∂rowMeasure d) =
      ∫ z, f (z.1,z.2-s) * g z ∂rowMeasure d := by
  let e := (MeasurableEquiv.refl (RowIndex d)).prodCongr (MeasurableEquiv.addRight s)
  have he : MeasurePreserving e (rowMeasure d) (rowMeasure d) := row_slide d s
  rw [← he.integral_comp' (fun z => f (z.1,z.2-s)*g z)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  change f z * g (z.1,z.2+s) = f (z.1,z.2+s-s) * g (z.1,z.2+s)
  rw [add_sub_cancel_right]

variable (J : JointRows hS q Q κ) (C : Cutoff)

lemma displacedBand_eq (j : Fin 2) (M s : ℝ) (p : ℝ × Y) :
    displacedBand J C j M s p =
      ∫ z, Cut.density C j M (z.1,z.2-s) * J.phase p z ∂rowMeasure d :=
  shift_density (Cut.density C j M) (J.phase p) s

lemma displacedDamping_eq (j : Fin 2) (M s : ℝ) (p : ℝ × Y) :
    displacedDamping J C j M s p =
      ∫ z, |Cut.density C j M (z.1,z.2-s)| * J.loss p z ∂rowMeasure d :=
  shift_density (fun z => |Cut.density C j M z|) (J.loss p) s

lemma displacedLoss_eq (ε N x t b : ℝ) (p : ℝ × Y) :
    displacedLoss J C ε N x t b p =
      ∫ z, |rowWeight C (ε*N) N x t z.1 (z.2-N*b)| * J.loss p z ∂rowMeasure d :=
  shift_density (fun z => |rowWeight C (ε*N) N x t z.1 z.2|) (J.loss p) (N*b)

lemma measurable_displacedBand (j : Fin 2) (M s : ℝ) :
    Measurable (displacedBand J C j M s) := by
  simp_rw [funext (displacedBand_eq J C j M s)]
  exact measurable_weighted (rowMeasure d)
    ((measurable_density C j M).comp (measurable_fst.prodMk (measurable_snd.sub_const s)))
    J.measurable_phase

lemma measurable_displacedDamping (j : Fin 2) (M s : ℝ) :
    Measurable (displacedDamping J C j M s) := by
  rw [funext (displacedDamping_eq J C j M s)]
  exact measurable_weighted (rowMeasure d)
    ((measurable_density C j M).comp (measurable_fst.prodMk (measurable_snd.sub_const s))).abs
    J.measurable_loss

lemma measurable_displacedLoss (ε N x t b : ℝ) :
    Measurable (displacedLoss J C ε N x t b) := by
  rw [funext (displacedLoss_eq J C ε N x t b)]
  exact measurable_weighted (rowMeasure d)
    ((rowWeight_measurable C d (ε*N) N x t).comp
      (measurable_fst.prodMk (measurable_snd.sub_const (N*b)))).abs J.measurable_loss

end Kpz.Headline.Static.Correlation
