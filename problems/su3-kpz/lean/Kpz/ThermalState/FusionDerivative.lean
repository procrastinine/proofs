import Kpz.ThermalState.FusionVariation

/-!
# Both logarithmic derivatives in real coordinates
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


lemma log_derivative {f : ℝ → ℂ} {c : ℂ} {t : ℝ}
    (h : HasDerivAt f c t) (hn : f t ≠ 0) :
    HasDerivAt (fun r => Real.log ‖f r‖) (c / f t).re t := by
  have hn' : ‖f t‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hn)
  have hh := ((h.norm_sq.log hn').div_const 2)
  have he : (fun r => Real.log (‖f r‖^2) / 2) = fun r => Real.log ‖f r‖ := by
    funext r
    rw [Real.log_pow]
    push_cast
    ring
  rw [he] at hh
  apply hh.congr_deriv
  rw [real_inner_eq_re_inner ℂ,RCLike.inner_apply,Complex.div_re,Complex.normSq_eq_norm_sq]
  change 2 * (c * (starRingEnd ℂ) (f t)).re / _ / _ = _
  rw [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

lemma inside_real (u : ℝ) : Jet.Strip.inside (u:ℂ) := by simp [Jet.Strip.inside]

lemma inside_top (u : ℝ) : Jet.Strip.inside ((u:ℂ)+Complex.I/2) := by
  norm_num [Jet.Strip.inside]

lemma inside_bottom (u : ℝ) : Jet.Strip.inside ((u:ℂ)-Complex.I/2) := by
  norm_num [Jet.Strip.inside]

variable {Z : ℝ → Family d} (h : Regular Z)

namespace Regular

include h

lemma value (t : ℝ) (i : RowIndex d) (u : ℝ) :
    Z t i u = ((Z t i u).re : ℂ) :=
  Complex.ext rfl (h.positive t i u).2

lemma log_norm (t : ℝ) (i : RowIndex d) (u : ℝ) :
    Real.log ‖Z t i u‖ = logarithm (Z t) i u := by
  unfold logarithm
  conv_lhs => rw [h.value t i u,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (h.positive t i u).1]

lemma exp_sum (t : ℝ) (A : Finset (RowIndex d)) (u : ℝ) :
    (Real.exp (∑ i ∈ A, logarithm (Z t) i u) : ℂ) = ∏ i ∈ A, Z t i u := by
  rw [Real.exp_sum,Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun j _ => by
    rw [logarithm,Real.exp_log (h.positive t j u).1,←h.value]

lemma log_norm_deriv (t : ℝ) (i : RowIndex d) {z : ℂ} (hz : Jet.Strip.inside z) :
    HasDerivAt (fun r => Real.log ‖Z r i z‖) (Fusion.first Z t i z).re t :=
  log_derivative (h.holomorphic.derivative t i hz) (h.nonzero _ _ _ hz)

lemma real_deriv (t : ℝ) (i : RowIndex d) {z : ℂ} (hz : Jet.Strip.inside z) :
    HasDerivAt (fun r => (Fusion.first Z r i z).re) (Fusion.second Z t i z).re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (h.first.derivative t i hz)

lemma log_deriv (t : ℝ) (i : RowIndex d) (u : ℝ) :
    HasDerivAt (fun r => logarithm (Z r) i u) (realPart (Fusion.first Z t) i u) t := by
  simpa only [h.log_norm,realPart] using h.log_norm_deriv t i (inside_real u)

lemma second_eq (t : ℝ) (i : RowIndex d) (u : ℝ) :
    realPart (Fusion.second Z t) i u =
      deriv (deriv fun r => logarithm (Z r) i u) t := by
  have hh : (deriv fun r => logarithm (Z r) i u) =
      fun r => (Fusion.first Z r i u).re := funext fun r => (h.log_deriv r i u).deriv
  rw [hh,(h.real_deriv t i (inside_real u)).deriv]
  rfl

end Regular

end Kpz.ThermalState.Fusion
