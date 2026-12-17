import Kpz.ThermalState.FusionMix

/-!
# The differentiated rectangular fusion relation
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


def line (B D : Field d) (t : ℝ) : Field d := fun i u => B i u + t * D i u

def edgeValue (F : Family d) : Field d := fun i u =>
  (F i ((u:ℂ)+Complex.I/2)).re + (F i ((u:ℂ)-Complex.I/2)).re

def driver (p w b : Field d) : Field d := fun i u =>
  (1-p i u)*horizontal w i u + p i u * vertical w i u + b i u

def curvatureSource (Z : ℝ → Family d) (B D : Field d) (t : ℝ) : Field d :=
  let p := probability (Z t) (line B D t)
  fun i u => p i u * (1-p i u) * (tilt (realPart (first Z t)) D i u)^2

lemma curvatureSource_nonneg (Z : ℝ → Family d) (B D : Field d) (t : ℝ)
    (i : RowIndex d) (u : ℝ) : 0 ≤ curvatureSource Z B D t i u :=
  mul_nonneg (mul_nonneg (probability_mem _ _ _ _).1.le
    (sub_nonneg.mpr (probability_mem _ _ _ _).2.le)) (sq_nonneg _)

variable {Z : ℝ → Family d} {B D : Field d}
  (h : Regular Z) (he : ∀ t, Equation (Z t) (line B D t))

lemma line_deriv (B D : Field d) (i : RowIndex d) (u t : ℝ) :
    HasDerivAt (fun r => line B D r i u) (D i u) t := by
  simpa only [line,one_mul] using (((hasDerivAt_id' t).mul_const (D i u)).const_add (B i u))

include h he

lemma log_product (i : RowIndex d) (u t : ℝ) :
    Real.log ‖Z t i ((u:ℂ)+Complex.I/2)‖ + Real.log ‖Z t i ((u:ℂ)-Complex.I/2)‖ =
      valueAt (base i) (horizontal (logarithm (Z t)) i u)
        (vertical (logarithm (Z t)) i u) (line B D t i u) := by
  have h₁ := norm_ne_zero_iff.mpr (h.nonzero t i _ (inside_top u))
  have h₂ := norm_ne_zero_iff.mpr (h.nonzero t i _ (inside_bottom u))
  rw [← Real.log_mul h₁ h₂,← norm_mul,he t i u,← h.exp_sum,← h.exp_sum t (V i),
    ← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_add,mixture,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos (Real.exp_pos _)
      (mix_pos (base_mem i) _)), Real.log_mul (Real.exp_pos _).ne'
      (mix_pos (base_mem i) _).ne',Real.log_exp]
  rfl

lemma slope (i : RowIndex d) (u t : ℝ) :
    edgeValue (first Z t) i u =
      slopeAt (base i) (probability (Z t) (line B D t) i u)
        (horizontal (realPart (first Z t)) i u)
        (vertical (realPart (first Z t)) i u) (D i u) := by
  have hh := (h.log_norm_deriv t i (inside_top u)).add
    (h.log_norm_deriv t i (inside_bottom u))
  apply hh.unique
  simp only [Pi.add_def,log_product h he]
  exact derivative_valueAt (base_mem i)
    (HasDerivAt.fun_sum (u:=H i) fun j _ => h.log_deriv t j u)
    (HasDerivAt.fun_sum (u:=V i) fun j _ => h.log_deriv t j u)
    (line_deriv B D i u t)

lemma curvature (t : ℝ) :
    edgeValue (second Z t) =
      driver (probability (Z t) (line B D t)) (realPart (second Z t))
        (curvatureSource Z B D t) := by
  funext i u
  have hh : HasDerivAt (fun r => edgeValue (first Z r) i u)
      (edgeValue (second Z t) i u) t :=
    (h.real_deriv t i (inside_top u)).add (h.real_deriv t i (inside_bottom u))
  simp only [slope h he] at hh
  apply hh.unique
  exact derivative_slopeAt (base_mem i)
    (HasDerivAt.fun_sum (u:=H i) fun j _ => h.log_deriv t j u)
    (HasDerivAt.fun_sum (u:=V i) fun j _ => h.log_deriv t j u)
    (line_deriv B D i u t)
    (HasDerivAt.fun_sum (u:=H i) fun j _ => h.real_deriv t j (inside_real u))
    (HasDerivAt.fun_sum (u:=V i) fun j _ => h.real_deriv t j (inside_real u))

end Kpz.ThermalState.Fusion
