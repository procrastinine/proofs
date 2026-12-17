import Kpz.ModeExclusion.FejerModulation

/-!
# Total mass and linear tests of two modulated intervals
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology Kpz.Transport
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate.Clock
open scoped ENNReal

namespace Kpz.Profile.Gauge.Rectangular

variable {P R L h x y : ℝ} {j : ℕ}

def test (F : ℝ → ℝ) (R h : ℝ) (u : Fin j → ℝ) :=
  ∑ i, ∑ l, (u i/R)*(u l/R) *
    cosineIncrement (fun p => cos ((((l:ℝ)-i)*(R^2/j)+4*h)*p)*F p) (R^2/j)

def spectrum (j : ℕ) (P R p : ℝ) :=
  ‖1-phase (R^2/j*p)‖^2 * pairWeight j P R p

variable {F : ℝ → ℝ}

lemma wave_integral (hm : Measurable F) (hb : ∀ p, |F p| ≤ 1) (R h : ℝ) (u : Fin j → ℝ) :
    Integrable (fun p => ‖1-phase (R^2/j*p)‖^2 * waveSum R h p u * F p) momentumMeasure ∧
    (∫ p, ‖1-phase (R^2/j*p)‖^2 * waveSum R h p u * F p ∂momentumMeasure) =
      test F R h u := by
  let B (i l : Fin j) (p : ℝ) := (u i/R)*(u l/R) * (‖1-phase (R^2/j*p)‖^2 *
    (cos ((((l:ℝ)-i)*(R^2/j)+4*h)*p)*F p))
  have hB (i l) : Integrable (B i l) momentumMeasure := by
    apply Integrable.const_mul
    apply increment_integrable (by fun_prop)
    intro p
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans (hb _)
  have he (p : ℝ) : ‖1-phase (R^2/j*p)‖^2 * waveSum R h p u * F p =
      ∑ i, ∑ l, B i l p := by
    simp only [waveSum,Finset.mul_sum,Finset.sum_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
    unfold B
    ring
  simp_rw [he]
  have hi (i) : Integrable (fun p => ∑ l, B i l p) momentumMeasure :=
    integrable_finsetSum _ fun l _ => hB i l
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun l _ => hB i l)]
  exact sum_congr rfl fun l _ => integral_const_mul _ _

lemma spectrum_integral (hm : Measurable F) (hb : ∀ p, |F p| ≤ 1) (j : ℕ) (P R h : ℝ) :
    Integrable (fun p => spectrum j P R p * cos (4*h*p) * F p) momentumMeasure ∧
    (∫ p, spectrum j P R p * cos (4*h*p) * F p ∂momentumMeasure) =
      test F R h (trig cos P R j) + test F R h (trig sin P R j) := by
  have ha := wave_integral hm hb R h (trig cos P R j)
  have hs := wave_integral hm hb R h (trig sin P R j)
  have he (p : ℝ) : spectrum j P R p * cos (4*h*p) =
      ‖1-phase (R^2/j*p)‖^2 * (waveSum R h p (trig cos P R j) + waveSum R h p (trig sin P R j)) := by
    rw [waveSum_formula,spectrum,mul_assoc]
  simp_rw [he,mul_add,add_mul]
  exact ⟨ha.1.add hs.1,by rw [integral_add ha.1 hs.1,ha.2,hs.2]⟩

end Kpz.Profile.Gauge.Rectangular
