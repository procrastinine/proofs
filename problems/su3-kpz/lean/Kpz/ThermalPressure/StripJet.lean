import Kpz.ThermalPressure.KernelMass
import Kpz.Profile.JetSide

/-!
# Reading every hierarchy derivative from an interior pair of rapidity lines
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


open Jet Set
variable {f : ℂ → ℂ} {t C x : ℝ}

/-- The kernel differentiated in the position of its centre. -/
def stripJet (j : ℕ) (t x : ℝ) := (-1:ℝ)^j * iteratedDeriv j strip (x/t) / t^(j+1)

lemma stripJet_zero (t : ℝ) : stripJet 0 t = Strip.density 0 t := by
  funext x
  simp [stripJet,Strip.density_zero]

lemma stripJet_cont (j : ℕ) (t : ℝ) : Continuous (stripJet j t) :=
  (continuous_const.mul ((strip_jet_smooth j).continuous.comp
    (continuous_id'.div_const t))).div_const _

lemma stripJet_deriv (j : ℕ) (t x y : ℝ) :
    HasDerivAt (fun u => stripJet j t (y-u)) (stripJet (j+1) t (y-x)) x := by
  have hs := (strip_jet_smooth j).differentiable (by simp)
  have hx := ((hasDerivAt_id' x).const_sub y).div_const t
  have hd := ((hs ((y-x)/t)).hasDerivAt.comp x hx).const_mul ((-1:ℝ)^j)
  unfold stripJet
  refine (hd.div_const (t^(j+1))).congr_deriv ?_
  rw [iteratedDeriv_succ,pow_succ (-1:ℝ),pow_succ t (j+1)]
  simp only [div_eq_mul_inv,mul_inv]
  ring

lemma stripJet_bound (j : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, 0 < t → ∀ x,
      |stripJet j t x| ≤ (D/t^j) * |Strip.density 0 t x| := by
  obtain ⟨D,hD,hd⟩ := strip_jet_decay j
  refine ⟨D,hD,fun t ht x => ?_⟩
  simp only [stripJet,Strip.density_zero,abs_div,abs_mul,abs_pow,abs_neg,abs_one,
    one_pow,one_mul,abs_of_pos ht,abs_of_pos (strip_pos _),pow_succ]
  rw [div_mul_div_comm]
  exact div_le_div_of_nonneg_right (hd _) (by positivity)

variable (h : Strip.Bounds f t C)
include h

lemma stripJet_leg (j : ℕ) :
    ∃ w : ℝ → ℝ, Integrable w ∧ ∀ x, |x| ≤ 1 →
      Integrable (fun y => stripJet j t (y-x) * Strip.sides f t y) ∧
      ∀ y, ‖stripJet j t (y-x) * Strip.sides f t y‖ ≤ w y := by
  obtain ⟨D,hD,hd⟩ := stripJet_bound j
  let w : ℝ → ℝ := fun y => (D/t^j)*((2*C*(π/t/t*exp π))*(1/(1+|y|)^2))
  have hw : Integrable w := (((cauchy_kernel (show (0:ℝ)<1 by norm_num)).1.const_mul
    (2*C*(π/t/t*exp π))).const_mul (D/t^j))
  refine ⟨w,hw,fun x hx => ?_⟩
  have ht := h.pos
  have hh (y : ℝ) : ‖stripJet j t (y-x) * Strip.sides f t y‖ ≤ w y := by
    rw [Real.norm_eq_abs,abs_mul]
    refine (mul_le_mul_of_nonneg_right (hd t ht _) (abs_nonneg _)).trans ?_
    rw [mul_assoc,←abs_mul,← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h.majorant 0 hx y) (by positivity)
  exact ⟨hw.mono' (((stripJet_cont j t).comp (continuous_id'.sub continuous_const)).mul
    h.sides_cont).aestronglyMeasurable (ae_of_all _ hh),hh⟩

theorem stripJet_center (j : ℕ) {x : ℝ} (hx : |x| < 1) :
    iteratedDeriv j (fun y : ℝ => (f y).re) x =
      ∫ y, stripJet j t (y-x) * Strip.sides f t y := by
  induction j generalizing x with
  | zero => rw [iteratedDeriv_zero,stripJet_zero,h.extension]
  | succ j ih =>
    have he : iteratedDeriv j (fun y : ℝ => (f y).re) =ᶠ[𝓝 x]
        fun z => ∫ y, stripJet j t (y-z) * Strip.sides f t y :=
      Filter.Eventually.mono (show ∀ᶠ z : ℝ in 𝓝 x, |z| < 1 from
        (isOpen_lt continuous_id.abs continuous_const).mem_nhds hx) fun z hz => ih hz
    obtain ⟨_,_,hj⟩ := stripJet_leg h j
    obtain ⟨w,hw,hj'⟩ := stripJet_leg h (j+1)
    have hs : {z : ℝ | |z| < 1} ∈ 𝓝 x :=
      (isOpen_lt continuous_id.abs continuous_const).mem_nhds hx
    have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ:=volume) (𝕜:=ℝ) (x₀:=x)
      (F:=fun z y => stripJet j t (y-z) * Strip.sides f t y)
      (F':=fun z y => stripJet (j+1) t (y-z) * Strip.sides f t y)
      (bound:=w) hs
      (Filter.Eventually.mono (show ∀ᶠ z : ℝ in 𝓝 x, |z| < 1 from hs) fun z hz => (hj z (le_of_lt hz)).1.aestronglyMeasurable)
      (hj _ hx.le).1 (hj' _ hx.le).1.aestronglyMeasurable
      (ae_of_all _ fun y z hz => (hj' z (le_of_lt hz)).2 y) hw
      (ae_of_all _ fun y z _ => (stripJet_deriv j t z y).mul_const _)
    rw [iteratedDeriv_succ,he.deriv_eq,hd.2.deriv]

end Kpz.ThermalPressure
