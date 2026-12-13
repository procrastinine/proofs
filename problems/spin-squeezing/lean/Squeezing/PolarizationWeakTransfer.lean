module

public import Squeezing.PolarizationCostCeiling
public import Squeezing.PolarizationCurvature

@[expose] public section

/-!
# Finite inverse-cost estimate below the fifth-root threshold
-/

noncomputable section
namespace Squeezing.Polarization
open ChainOperators Mixed MixedNoise OAT CubicTime PairNoise
open GraphCost (compactness particles_top)
open Filter
open scoped Topology

variable {m : ℕ} {σ : Op (m+2)} {b t r C d e W y z u q : ℝ}
variable {n : ℕ → ℕ} {ρ : ∀ k, Op (n k+2)} {p s R : ℕ → ℝ} {K : ℝ}

def margin (m : ℕ) (b r C : ℝ) := scaledInput m b + C*r/fifth m

def movement (m : ℕ) (b t : ℝ) := b*|t|/fifth m

theorem comparison (h : ProductCost.Transfer σ b t r)
    (hb : 0 < b) (hr : 0 ≤ r) (ht : |t/Real.sqrt (particles m)| ≤ C) :
    b*fifth m ≤ margin m b r C ∧
    |magnetization σ| * fifth m ≤ margin m b r C ∧
    |cross σ| ≤ (movement m b t + margin m b r C)*fifth m := by
  have hw := fifth_pos m
  have hn := size_pos m
  have hc := (abs_nonneg _).trans ht
  have hl := input_pos m hb
  have he : |t| * r/Real.sqrt (particles m) ≤ C*r := by
    rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)] at ht
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right ht hr
  have hv : |polarization m b (t/particles m)| ≤ b := by
    rw [polarization,abs_mul,abs_of_pos hb,abs_pow]
    exact mul_le_of_le_one_right hb.le
      (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _))
  refine ⟨le_add_of_nonneg_right (by positivity),?_,?_⟩
  · have hm := (abs_sub_abs_le_abs_sub _ _).trans h.contrast
    have hh : |t| * r/particles m * fifth m ≤ C*r/fifth m := by
      calc
        _ = (|t| * r/Real.sqrt (particles m)) * (fifth m/Real.sqrt (particles m)) := by
          rw [div_mul_div_comm,←sq,Real.sq_sqrt hn.le]; ring
        _ ≤ C*r*(1/fifth m) := by
          apply mul_le_mul he _ (by positivity) (by positivity)
          rw [div_le_div_iff₀ (by positivity) (by positivity),←sq,one_mul]
          exact fifth_dominates m
        _ = _ := by ring
    change _ ≤ b*fifth m + _
    linarith only [hh,mul_le_mul_of_nonneg_right (show |magnetization σ| ≤
      b + |t| * r/particles m by linarith only [hm,hv]) hw.le]
  refine h.cross_le.trans ?_
  rw [abs_of_pos hb,mul_add,←mul_div_assoc,add_mul,movement,div_mul_cancel₀ _ hw.ne',
    margin,add_mul,div_mul_cancel₀ _ hw.ne',mul_comm |t|]
  exact add_le_add le_rfl (he.trans (le_add_of_nonneg_left (by positivity)))

theorem curvature_survives (h : ProductCost.Transfer σ b t r)
    (hb : 0 < b) (hl : scaledInput m b ≤ 1) (hd : 0 < d)
    (hi : d*(b*|t|^3/particles m) ≤ Real.sqrt (determinant m b (t/particles m)))
    (hr : r/(particles m)^(1/10:ℝ)*scaledInput m b ≤ d/2)
    (hq : 1 ≤ movement m b t) :
    d/2 * movement m b t ≤ Real.sqrt (spinDet σ) := by
  have he := high_curvature hb (fifth_one m) hl hq hd hr
  rw [fifth_pow,div_mul_div_comm |t|,fifth_root] at he
  have hh := (abs_le.mp h.residual).1
  unfold movement
  linarith only [hh,he,hi]

theorem ceiling (h : ProductCost.Transfer σ b t r) (hb : 0 < b)
    (hs : magnetization σ ^ 2 ≤ b^2 * spinDet σ)
    (hd : 0 < d) (hr : 0 ≤ r) (ht : |t/Real.sqrt (particles m)| ≤ C)
    (hi : d*(b*|t|^3/particles m) ≤ Real.sqrt (determinant m b (t/particles m)))
    (hz : margin m b r C ≤ 1) (he : r/(particles m)^(1/10:ℝ)*scaledInput m b ≤ d/2) :
    GainBound σ ((7+5/(d/2)^2) * margin m b r C^2) := by
  obtain ⟨hw,hm,hc⟩ := comparison h hb hr ht
  rcases le_total (movement m b t) 1 with hq | hq
  · have hu : 0 ≤ 5/(d/2)^2 := by positivity
    exact GainBound.mono h.centered
      (small_prediction h.centered hs hb.le (fifth_one _) hw hz hm hc hq)
      (mul_le_mul_of_nonneg_right (by linarith only [hu]) (sq_nonneg _))
  have hh := curvature_survives h hb (hw.trans hz) hd hi he hq
  exact GainBound.mono h.centered
    (large_prediction h.centered (fifth_one m) hz hm hc hq (half_pos hd) hh)
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

end Squeezing.Polarization
