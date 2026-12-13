module

public import Kpz.Profile.WaveSquareJetEdge
public import Kpz.Profile.WaveSquareEntries
public import Kpz.Profile.WaveSquareLoop
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Measurable matrix families for a variation of one edge

A continuous edge has a measurable derivative functional when the
derivative is taken to be zero at points where it does not exist. This
lets us integrate a variation on the full product of the two sample spaces.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Square

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {B : Ω → Operator n}

lemma Rotation.Coefficients.along {Ξ : Type*} [MeasurableSpace Ξ] {p : Ξ → Ω}
    (hb : Rotation.Coefficients B) (hp : Measurable p) :
    Rotation.Coefficients (B ∘ p) := by
  unfold Rotation.Coefficients at *
  exact hb.comp hp

lemma Rotation.Coefficients.normalized_measurable (hb : Rotation.Coefficients B) :
    Measurable (fun x => normalized (B x)) := by
  simp only [normalized,trace,diag_apply]
  exact measurable_const.mul (Finset.univ.measurable_fun_sum fun i _ => hb.entry i i)

lemma Rotation.Coefficients.extreme_measurable (hb : Rotation.Coefficients B) :
    Measurable (extreme ∘ B) := hb.norm.sup hb.inv.norm

namespace Disk.Table

lemma jet_coefficients : Rotation.Coefficients (jet (n := n)) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  let f := fun X : Edge n => fun z : ℂ => value X z i j
  have hf : Continuous (Function.uncurry f) := value_continuous.matrix_elem _ _
  exact ((measurable_deriv_with_param hf).comp (measurable_id.prodMk
    (measurable_const (a := (0:ℂ))))).neg

lemma loop_coefficients {A : Ω → Table n} {z : Ω → ℂ} (hA : Measurable A)
    (hz : Measurable z) :
    Rotation.Coefficients (fun x => loop 1 (z x) (A x)) := by
  have hm : Measurable (fun x => (A x, near 1 (z x), far 1 (z x))) :=
    by
      unfold near far
      exact hA.prodMk ((measurable_const.sub (hz.div_const (↑(1:ℝ)))).prodMk
        (measurable_const.add (measurable_const.div hz)))
  have he := (Rotation.Coefficients.continuous (ratio_continuous (n := n))).along hm
  exact he

end Disk.Table

end Kpz.Profile.UniformColour.Certificate.Square
