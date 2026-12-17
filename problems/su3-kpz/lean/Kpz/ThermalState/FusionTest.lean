import Kpz.ThermalState.FusionTable
import Kpz.Profile.JetBoundary

/-!
# Testing the two translates against a bounded continuous function
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


open Jet.Cauchy
open scoped BoundedContinuousFunction

def dilute (φ : ℝ →ᵇ ℂ) (b : ℝ) := ∫ x : ℝ, φ (b*x) * (law 1 x : ℂ)

lemma dilute_continuous (φ : ℝ →ᵇ ℂ) : Continuous (dilute φ) := by
  have hb : (0:ℝ)<1 := by norm_num
  apply continuous_iff_continuousAt.mpr
  intro b
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun t x => φ (t*x) * (law 1 x:ℂ))
    (f := fun x => φ (b*x) * (law 1 x:ℂ)) (fun x => ‖φ‖ * law 1 x)
    (.of_forall fun a => ?_) (.of_forall fun a => .of_forall fun x => ?_)
    ((Jet.Cauchy.size hb).1.const_mul _) (.of_forall fun x => ?_)
  · exact ((φ.continuous.comp (continuous_const.mul continuous_id')).mul
      (Complex.continuous_ofReal.comp (law_continuous hb))).aestronglyMeasurable
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (law_pos hb _)]
    exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm _) (law_pos hb _).le
  · exact ((φ.continuous.comp (continuous_id'.mul continuous_const)).mul
      continuous_const).continuousAt

lemma dilute_zero (φ : ℝ →ᵇ ℂ) : dilute φ 0 = φ 0 := by
  simp [dilute,integral_const_mul,integral_complex_ofReal,(Jet.Cauchy.size (show (0:ℝ)<1 by norm_num)).2]

lemma law_integrable (φ : ℝ →ᵇ ℂ) (b : ℝ) (hb : 0 ≤ b) :
    Integrable (fun x => φ x * (law b x : ℂ)) := by
  rcases hb.eq_or_lt with he|hp
  · rw [←he];simp [law]
  exact (Jet.Cauchy.size hp).1.ofReal.bdd_mul φ.continuous.aestronglyMeasurable
    (.of_forall φ.norm_coe_le_norm)

lemma dilute_scale (φ : ℝ →ᵇ ℂ) {b : ℝ} (hb : 0 < b) :
    (∫ x, φ x * (law b x : ℂ)) = dilute φ b := by
  have he := Measure.integral_comp_mul_left (fun x => φ x * (law b x:ℂ)) b
  have hu : ∀ x, φ (b*x) * (law b (b*x):ℂ) = ((b:ℂ)⁻¹) * (φ (b*x) * (law 1 x:ℂ)) := by
    intro x
    rw [Jet.Cauchy.scale hb]
    push_cast;ring
  simp only [hu,integral_const_mul,abs_of_pos (inv_pos.mpr hb),Complex.real_smul,
    Complex.ofReal_inv] at he
  exact (mul_left_cancel₀ (inv_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne')) he).symm

lemma phase_law (b u : ℝ) (hb : 0 ≤ b) :
    pairPhase (b/2) u = ((2*π:ℝ):ℂ) * (law b u:ℂ) := by
  rcases hb.eq_or_lt with h|h
  · rw [←h];simp [pairPhase,law]
  rw [pairPhase,phase_difference (by positivity),← Complex.ofReal_mul]
  congr 1
  unfold law denominator
  rw [show (b/2)^2 = b^2/4 by ring]
  field_simp

def edgePair (k : ℤ) (y u : ℝ) :=
  read (u+Complex.I*y) (atom k) + read (u-Complex.I*y) (atom k)

lemma edge_pair {k : ℤ} {y : ℝ} (u : ℝ) (hl : 0 ≤ (k:ℝ)-2*y) (hr : 0 ≤ (k:ℝ)+2*y) :
    edgePair k y u =
      ((2*π:ℝ):ℂ)*((law (k+2*y) u:ℂ) + (law (k-2*y) u:ℂ)) := by
  rw [mul_add,←phase_law _ _ hl,←phase_law _ _ hr,edgePair,read_atom,read_atom]
  unfold pairPhase phaseDerivative
  push_cast;ring_nf

end Kpz.ThermalState.Fusion
