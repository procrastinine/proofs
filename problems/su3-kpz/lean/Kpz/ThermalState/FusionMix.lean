import Kpz.ThermalState.FusionDerivative

/-!
# The Hessian of the two-term fusion formula
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


def mix (p x : ℝ) := (1-p) + p * Real.exp x

lemma mix_pos {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (x : ℝ) : 0 < mix p x :=
  add_pos (sub_pos.mpr hp.2) (mul_pos hp.1 (Real.exp_pos _))

lemma mixture (p A B s : ℝ) :
    (1-p) * Real.exp (-p*s) * Real.exp A + p * Real.exp ((1-p)*s) * Real.exp B =
      Real.exp (A-p*s) * mix p (B-A+s) := by
  rw [mix,mul_add,←mul_assoc _ p, mul_assoc (Real.exp _) p,
    mul_left_comm _ p,← Real.exp_add,show A-p*s+(B-A+s) = (1-p)*s+B by ring,
    sub_eq_add_neg A,neg_mul,Real.exp_add,Real.exp_add]
  ring

variable {f g s : ℝ → ℝ} {p t a b c : ℝ}

lemma log_mix (hp : p ∈ Set.Ioo (0:ℝ) 1) (h : HasDerivAt f a t) :
    HasDerivAt (fun x => Real.log (mix p (f x))) (tilted p (f t) * a) t := by
  apply (((h.exp.const_mul p).const_add (1-p)).log (mix_pos hp (f t)).ne').congr_deriv
  unfold tilted
  ring

lemma d_tilted (hp : p ∈ Set.Ioo (0:ℝ) 1) (h : HasDerivAt f a t) :
    HasDerivAt (fun x => tilted p (f x))
      (tilted p (f t) * (1-tilted p (f t)) * a) t := by
  have hh := h.exp.const_mul p
  apply (hh.div (hh.const_add (1-p)) (mix_pos hp (f t)).ne').congr_deriv
  have hn : 1-p+p*Real.exp (f t) ≠ 0 := (mix_pos hp _).ne'
  unfold tilted
  field_simp

def valueAt (p A B s : ℝ) := A - p*s + Real.log (mix p (B-A+s))

def slopeAt (p P a b c : ℝ) := a - p*c + P*(b-a+c)

lemma derivative_valueAt (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) (hs : HasDerivAt s c t) :
    HasDerivAt (fun x => valueAt p (f x) (g x) (s x))
      (slopeAt p (tilted p (g t - f t + s t)) a b c) t :=
  (hf.sub (hs.const_mul p)).add (log_mix hp ((hg.sub hf).add hs))

lemma derivative_slopeAt {f' g' : ℝ → ℝ} {A B : ℝ}
    (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hf : HasDerivAt f (f' t) t) (hg : HasDerivAt g (g' t) t)
    (hs : HasDerivAt s c t) (hf' : HasDerivAt f' A t) (hg' : HasDerivAt g' B t) :
    let P := tilted p (g t - f t + s t)
    HasDerivAt (fun x => slopeAt p (tilted p (g x - f x + s x)) (f' x) (g' x) c)
      ((1-P)*A + P*B + P*(1-P)*(g' t - f' t + c)^2) t := by
  have hh := d_tilted hp ((hg.sub hf).add hs)
  apply ((hf'.sub_const (p*c)).add (hh.mul ((hg'.sub hf').add_const c))).congr_deriv
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

end Kpz.ThermalState.Fusion
