module

public import Mbl.Heisenberg.Collar.Gauge
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# Measurability of the spectral gauge

The formula for each approximation involves only measurable arithmetic
operations. Taking the limit and choosing the principal square root
therefore require no measurable choice of eigenvectors.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Collar

open Matrix Finset Spectral Filter MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {A X : Ω → Mat ι} {e : Ω → ι → ℝ}

lemma measurable_step (he : Measurable e) (ha : Measurable A) (hx : Measurable X)
    (s : Finset ι) : Measurable (fun ω => step (e ω) s (A ω) (X ω)) := by
  refine Matrix.measurable_iff.mpr fun i j => ?_
  simp only [step,Matrix.of_apply]
  split_ifs with h h'
  · exact (Matrix.measurable_iff.mp (hx.mul hx) i j).neg
  · exact Matrix.measurable_iff.mp (hx.mul hx) i j
  · have ht : Measurable (fun ω => select s + X ω) := measurable_const.add hx
    have hb := Matrix.measurable_iff.mp ((ht.mul ha).sub (ha.mul ht)) i j
    exact hb.div ((Complex.measurable_ofReal.comp ((measurable_pi_apply i).comp he)).sub
      (Complex.measurable_ofReal.comp ((measurable_pi_apply j).comp he)))

lemma measurable_projector (he : Measurable e) (ha : Measurable A) (s : Finset ι) :
    Measurable (fun ω => projector (e ω) s (A ω)) := by
  have hm (n : ℕ) : Measurable (fun ω => approx (e ω) s (A ω) n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih => exact measurable_step he ha ih s
  exact measurable_const.add (StronglyMeasurable.limUnder (l := atTop)
    (fun n => (hm n).stronglyMeasurable)).measurable

lemma measurable_root (he : Measurable e) (ha : Measurable A) (i : ι) :
    Measurable (fun ω => root (e ω) (A ω) i) := by
  exact (Matrix.measurable_iff.mp (measurable_projector he ha {i}) i i).pow_const
    ((2:ℂ)⁻¹)

lemma measurable_columns (he : Measurable e) (ha : Measurable A) :
    Measurable (fun ω => columns (e ω) (A ω)) := by
  refine Matrix.measurable_iff.mpr fun i j => ?_
  exact (Matrix.measurable_iff.mp (measurable_projector he ha {j}) i j).div
    (measurable_root he ha j)

lemma measurable_rows (he : Measurable e) (ha : Measurable A) :
    Measurable (fun ω => rows (e ω) (A ω)) := by
  refine Matrix.measurable_iff.mpr fun i j => ?_
  exact (Matrix.measurable_iff.mp (measurable_projector he ha {i}) i j).div
    (measurable_root he ha i)

end Mbl.Heisenberg.Collar
