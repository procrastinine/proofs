import Kpz.ModeExclusion.FejerDensity
import Kpz.Profile.WaveSpatial

/-!
# Second spatial differences and the response of a spin block
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology Kpz.Transport
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate.Clock
open scoped ENNReal

namespace Kpz.Profile.Gauge.Rectangular

variable {P R L h x y : ℝ} {j : ℕ}


variable {G : ℝ → ℝ}

private lemma cosine_density (hi : Integrable G) (x : ℝ) :
    Integrable (fun p => cos (x*p) * G p) :=
  hi.bdd_mul (by fun_prop) (c:=1)
    (.of_forall fun p => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)

private lemma response_identity (G : ℝ → ℝ) (x Z : ℝ) {p : ℝ} (hp : p ≠ 0) :
    weight 1 p / (2*π) * (‖1-phase (Z*p)‖^2 * (cos (x*p) * response G p)) =
      weight 1 p / (2*π) * (‖1-phase (Z*p)‖^2 * cos (p*x)) +
      (cos ((x+Z)*p)*G p + cos ((x-Z)*p)*G p - 2*(cos (x*p)*G p))/(2*π) := by
  rw [response,weight,show (-1-1:ℝ) = -2 by norm_num,Real.rpow_neg (abs_nonneg _),
    Real.rpow_two,sq_abs,(Window.chord_cost Z p).1,add_mul x Z p,sub_mul x Z p,
    cos_add,cos_sub,mul_comm p x]
  field_simp
  ring

theorem difference_formula (hi : Integrable G) (hc : Continuous (response G))
    (hb : ∀ p, |response G p| ≤ 1) (x Z : ℝ) :
    (|x+Z|+gamma G (x+Z))/2 + (|x-Z|+gamma G (x-Z))/2 -
        2*((|x|+gamma G x)/2) =
      cosineIncrement (fun p => cos (x*p)*response G p) Z := by
  have hp := cosine_density hi (x+Z)
  have hm := cosine_density hi (x-Z)
  have hx := cosine_density hi x
  have hs : Integrable (fun p => cos ((x+Z)*p)*G p + cos ((x-Z)*p)*G p) := hp.add hm
  have hd : Integrable (fun p =>
      (cos ((x+Z)*p)*G p + cos ((x-Z)*p)*G p - 2*(cos (x*p)*G p))/(2*π)) :=
    (hs.sub (hx.const_mul 2)).div_const _
  have hq := fromMomentum (increment_integrable (R:=fun p => cos (p*x)) (by fun_prop)
    (fun p => abs_cos_le_one _) Z)
  have ht := hq.2.trans (cosine_tent Z x)
  have hf := fromMomentum (increment_integrable (R:=fun p => cos (x*p) * response G p)
    (by fun_prop) (fun p => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans (hb p)) Z)
  rw [cosineIncrement,← hf.2,integral_congr_ae ((volume.ae_ne (0:ℝ)).mono
    fun p hp' => response_identity G x Z hp'),integral_add hq.1 hd,ht,← tent_abs,
    add_comm Z x,abs_sub_comm Z x,integral_div,integral_sub hs (hx.const_mul 2),
    integral_add hp hm,integral_const_mul,gamma_eq,gamma_eq,gamma_eq]
  ring

end Kpz.Profile.Gauge.Rectangular
