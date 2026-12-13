import Kpz.Profile.WaveSegmentRay
import Kpz.Profile.WaveSquareEntries
import Kpz.Profile.WaveSquareProbe
import Kpz.Profile.WaveUniformLogVariance

/-!
# Testing the norm of a quotient on a random direction
-/

noncomputable section

open Matrix MeasureTheory Real
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Rotation

open _root_.Kpz.Profile.UniformColour.Certificate.Angular _root_.Kpz.Profile.UniformColour.Certificate.Angular.RankOne

namespace Portion

variable {n k r l a : ℕ} {U V : Group n} {A : Operator n} {W : Matrix (Fin n) (Fin k) ℂ}


open Square.Disk Square.Disk.Table

variable {t : ℝ} {X : Group k → Fin k → ℂ}

lemma forward_entries (U : Group n) (hl : l ≤ n) (hr : r ≤ n) (z : ℂ) :
    Coefficients (fun B : Edge n => forward (value B z) U hl hr) := by
  have hv := Coefficients.continuous (fixed_value (n:=n) z)
  have ha : Measurable (fun B : Edge n => advance (value B z) U) :=
    measurable_advance hv.entry measurable_const
  have hm := Coefficients.continuous
    (show Continuous (fun V : Group n => layer V hl hr) from
      (screen_continuous hr).sub (screen_continuous hl))
  have hf : Coefficients (fun B : Edge n => layer (advance (value B z) U) hl hr) :=
    Measurable.comp hm ha
  exact (hf.mul hv).mul (Coefficients.const (layer U hl hr))

lemma energy_eq (U : Group n) (hl : l ≤ n) (hr : r ≤ n) (c : ℝ)
    (A : Operator n) (W : Matrix (Fin n) (Fin k) ℂ) (x : Fin k → ℂ) :
    intensity U hl hr c A (W *ᵥ x) =
      ∑ i, ‖((((exp (-c):ℝ):ℂ) • (forward A U hl hr * W)) *ᵥ x) i‖^2 := by
  rw [intensity,Matrix.smul_mulVec]
  simp only [Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,
    mul_pow,← Finset.mul_sum,mulVec_mulVec,show -2*c = -c + -c by ring,exp_add]
  rw [pow_two]

lemma probe [NeZero n] (U : Group n) (hl : l ≤ n) (hr : r ≤ n) (hlr : l ≤ r)
    (z : ℂ) (c t : ℝ) (he : plane W = layer U hl hr) (hX : UnitaryLaw (haar k) X) :
    Probe (axisLaw n t) (haar k) k
      (fun B => ‖(exp (-c):ℂ) • forward (value B z) U hl hr‖)
      (fun B G => intensity U hl hr c (value B z) (W *ᵥ X G)) := by
  have hf := forward_entries U hl hr z
  constructor
  · simp only [norm_smul]
    exact (measurable_const.mul hf.norm).aestronglyMeasurable
  · unfold Function.uncurry intensity
    have hv (i : Fin n) : Measurable (fun p : Edge n × Group k =>
        (forward (value p.1 z) U hl hr *ᵥ W *ᵥ X p.2) i) := by
      unfold Matrix.mulVec dotProduct
      exact Finset.measurable_sum _ fun j _ =>
        ((hf.entry i j).comp measurable_fst).mul
          (Finset.measurable_sum _ fun b _ => measurable_const.mul
            ((hX.measurable.eval (a:=b)).comp measurable_snd))
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => (hv i).norm.pow_const (2:ℕ))
  · intro B G; unfold intensity; positivity
  · refine ⟨X,hX,ae_of_all _ fun B => ⟨n,((exp (-c) : ℂ) •
      (forward (value B z) U hl hr * W)),NeZero.pos _,?_,ae_of_all _ fun G =>
        energy_eq U hl hr c (value B z) W (X G)⟩⟩
    rw [norm_smul,norm_smul,forward_norm _ U _ _ hlr he]

end Portion

end Kpz.Profile.UniformColour.Certificate.Square.Rotation
