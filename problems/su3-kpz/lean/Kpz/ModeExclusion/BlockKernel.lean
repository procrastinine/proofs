import Kpz.ModeExclusion.BlockSpin
import Kpz.Profile.WaveMomentumDominated
import Kpz.Profile.WaveFrequencyRate

/-!
# Fourier kernel of a unit spin block

Averaging the response over two intervals amounts to multiplying by
a squared sinc. We use the same cosine integral as for the variance
of a transferred charge.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ} {x y : ℤ} {v w : Hs d}

open Real MeasureTheory Kpz.Profile Kpz.Transport Kpz.Profile.UniformColour
open Kpz.Profile.UniformColour.Certificate Kpz.Profile.UniformColour.Certificate.Clock
open scoped ENNReal

def smeared (G : ℝ → ℝ) (t i j : ℕ) :=
  1/(2*π) * ∫ p : ℝ, sinc (p/2)^2 * cos (((i:ℝ)-j)*p) * response G (p*(t:ℝ)^(2/3:ℝ))

lemma unit_kernel (R : ℝ → ℝ) (x : ℝ) :
    cosineIncrement (fun k => cos (x*k) * R k) 1 =
      1/(2*π) * ∫ p : ℝ, sinc (p/2)^2 * cos (x*p) * R p := by
  have hm : Measurable (fun k => ENNReal.ofReal (weight 1 k / (2*π))) := by
    unfold weight
    fun_prop
  have hn (k : ℝ) : 0 ≤ weight 1 k / (2*π) := div_nonneg (weight_nonneg _ _) (by positivity)
  rw [cosineIncrement,momentumMeasure,integral_withDensity_eq_integral_toReal_smul hm (by simp),
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [volume.ae_ne (0:ℝ)] with p hp
  have he := Real.cos_two_mul_eq_one_sub (p/2)
  rw [show (2:ℝ)*(p/2) = p by ring] at he
  rw [smul_eq_mul,ENNReal.toReal_ofReal (hn _),(Window.chord_cost 1 p).1,one_mul,
    weight,show (-1-1:ℝ) = -2 by norm_num,Real.rpow_neg (abs_nonneg _),
    Real.rpow_two,sq_abs,sinc_of_ne_zero (by exact div_ne_zero hp two_ne_zero),he]
  field_simp
  ring

end Kpz.ModeExclusion.Microscopic
