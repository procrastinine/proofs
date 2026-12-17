import Kpz.ThermalPressure.JointSlope

/-!
# A finite difference suffices to estimate the true derivative
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut
open scoped Topology BigOperators

open Metric Set
open scoped ComplexConjugate

namespace Kpz.ThermalPressure

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {F : Ω → ℂ → ℂ} {t T B K L : ℝ} {z : ℂ}

open Angle


namespace PhaseEnergy

variable {f : ℂ → ℂ} {C : ℝ}
attribute [local irreducible] stripPhase pathDerivative
variable {x h : ℝ}

def extrapolate (f : ℂ → ℂ) (x h : ℝ) (z : ℂ) :=
  dslope f (x:ℂ) (↑(x+h) : ℂ) -
    (h:ℂ) * dslope (dslope f (x:ℂ)) (↑(x+h) : ℂ) z

lemma extrapolate_at : extrapolate f x h x = deriv f x := by
  have he := sub_smul_dslope (dslope f (x:ℂ)) ((x+h:ℝ):ℂ) (x:ℂ)
  rw [smul_eq_mul,dslope_same,show (x:ℂ) - ((x+h:ℝ):ℂ) = -h by push_cast; ring,
    neg_mul] at he
  unfold extrapolate
  linear_combination he

lemma divided_norm {a z : ℂ} {r : ℝ} (f : ℂ → ℂ) (hr : 0 < r) (hz : r ≤ ‖z-a‖) :
    ‖dslope f a z‖ ≤ (‖f z‖+‖f a‖)/r := by
  rw [le_div_iff₀ hr,mul_comm]
  refine (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans ?_
  rw [← norm_smul,sub_smul_dslope]
  exact norm_sub_le _ _

lemma extrapolate_bound (hf : PhasePath f) (hp : 0 < h) (hs : h ≤ 1/8)
    (hz : z ∈ sphere (x:ℂ) (1/4)) :
    ‖extrapolate f x h z‖^2 ≤ 8 * ‖dslope f (x:ℂ) ((x+h:ℝ):ℂ)‖^2 +
      4096 * h^2 * (‖f z - 1‖^2 + 4) := by
  have hz' : ‖z-x‖ = 1/4 := by rw [← dist_eq_norm,mem_sphere.mp hz]
  have hw : 1/8 ≤ ‖z - ((x+h:ℝ):ℂ)‖ := by
    have hh := norm_sub_norm_le (z - (x:ℂ)) (h:ℂ)
    rw [hz',Complex.norm_real,Real.norm_of_nonneg hp.le] at hh
    rw [Complex.ofReal_add,← sub_sub]
    linarith
  have hb := divided_norm f (by norm_num : (0:ℝ) < 1/4) hz'.ge
  rw [real_unit hf x] at hb
  have ha := divided_norm (dslope f (x:ℂ)) (by norm_num) hw
  let S := ‖dslope f (x:ℂ) ((x+h:ℝ):ℂ)‖
  let W := ‖f z-1‖
  have hh : ‖extrapolate f x h z‖ ≤ 2 * S + 32*h*(W+2) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le]
    have ht : ‖dslope (dslope f (x:ℂ)) ((x+h:ℝ):ℂ) z‖ ≤ 8*(4*(W+2)+S) := by
      have he := norm_le_norm_sub_add (f z) 1
      rw [norm_one] at he
      unfold W S
      linarith
    change S + _ ≤ _
    nlinarith [mul_le_mul_of_nonneg_left ht hp.le, mul_le_mul_of_nonneg_right hs
      (show 0 ≤ S from norm_nonneg _)]
  apply (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans
  change _ ≤ 8*S^2 + 4096*h^2*(W^2+4)
  nlinarith [sq_nonneg (2*S-32*h*(W+2)), sq_nonneg (h*(W-2))]

end PhaseEnergy

end Kpz.ThermalPressure
