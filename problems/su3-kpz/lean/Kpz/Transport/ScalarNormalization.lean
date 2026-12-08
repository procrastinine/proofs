import Kpz.Transport.ScalarMoments
import Kpz.Transport.ScalarWeights

/-! # Normalization of the scalar-model measures -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Kpz.Transport.Scalar

structure Parameters (x y : ℝ) : Prop where
  x_pos : 0 < x
  x_le : x ≤ 1
  y_ge : 1 ≤ y
  fast_small : 16 * (x ^ 3 * y ^ 9) ≤ 1
  slope_ne : slope x y ≠ 0
  amp_pos : 0 < amplitude x y
  amp_le : amplitude x y ≤ 1
  slow_pos : 0 < slowMass x y
  slow_le : slowMass x y ≤ 2

theorem eventually_parameters : ∀ᶠ t : ℝ in atTop, Parameters (rootD t) (rootL t) := by
  have h := (rootD_tendsto.pow 2).mul (rootD_mul_rootL_pow 9)
  have hf : Tendsto (fun t => 16 * (rootD t ^ 3 * rootL t ^ 9)) atTop (𝓝 0) := by
    convert h.const_mul (16 : ℝ) using 1
    · funext t; ring
    · norm_num
  filter_upwards [rootD_tendsto.eventually_le_const (by norm_num : (0:ℝ) < 1),
    rootL_tendsto.eventually_ge_atTop 1, hf.eventually_le_const (by norm_num : (0:ℝ)<1),
    slope_tendsto.eventually_const_lt (by norm_num : (0:ℝ)<3),
    amplitude_tendsto.eventually_const_lt (by norm_num : (0:ℝ)<2/3),
    amplitude_tendsto.eventually_le_const (by norm_num : (2/3:ℝ)<1),
    slowMass_tendsto.eventually_const_lt (by norm_num : (0:ℝ)<1),
    slowMass_tendsto.eventually_le_const (by norm_num : (1:ℝ)<2)] with t hx hy hf hs ha ha' hb hb'
  exact ⟨rootD_pos _, hx, hy, hf, hs.ne', ha, ha', hb, hb'⟩

namespace Parameters
variable {x y : ℝ} (h : Parameters x y)
include h

lemma y_pos : 0 < y := lt_of_lt_of_le zero_lt_one h.y_ge

lemma cut_le : x ^ 9 * y ^ 3 ≤ x ^ 6 := by
  have h3 : y ^ 3 ≤ y ^ 9 := pow_le_pow_right₀ h.y_ge (by norm_num)
  have h1 : x ^ 3 * y ^ 3 ≤ 1 :=
    (mul_le_mul_of_nonneg_left h3 (by positivity [h.x_pos])).trans (by linarith [h.fast_small])
  nlinarith [mul_nonneg (show 0 ≤ x ^ 6 by positivity [h.x_pos]) (sub_nonneg.mpr h1)]

lemma beta_pos : 0 < beta x y := by
  unfold beta
  positivity [h.x_pos, h.y_pos, h.slow_pos]

end Parameters

/-- The manuscript's current and charge at `D=x⁶`, `ε=x⁹`, `L=y³`. -/
def I (x y : ℝ) : Measure ℝ := current (x^6) (x^9) (y^3) (amplitude x y) (beta x y)
def S (x y : ℝ) : Measure ℝ := charge (x^6) (I x y)

private lemma rpow_values {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x ^ 6) ^ (2/3 : ℝ) = x ^ 4 ∧ (x ^ 9 * y^3) ^ (2/3 : ℝ) = x^6*y^2 ∧
    (x ^ 6) ^ (-4/3 : ℝ) = (x ^ 8)⁻¹ ∧
    (x ^ 9 * y^3) ^ (-4/3 : ℝ) = (x^12)⁻¹ * (y^4)⁻¹ := by
  rw [Real.mul_rpow (by positivity : 0 ≤ x ^ 9) (by positivity : 0 ≤ y ^ 3),
    Real.mul_rpow (by positivity : 0 ≤ x ^ 9) (by positivity : 0 ≤ y ^ 3)]
  norm_num [← Real.rpow_natCast_mul hx.le, ← Real.rpow_natCast_mul hy.le,
    Real.rpow_neg hx.le, Real.rpow_neg hy.le]

lemma I_univ {x y : ℝ} (h : Parameters x y) : I x y univ = 2 := by
  have hx := h.x_pos; have hy := h.y_pos
  have hcut := h.cut_le
  have hx6 : x ^ 6 ≤ 1 := pow_le_one₀ hx.le h.x_le
  obtain ⟨h1,h2,_,_⟩ := rpow_values hx hy
  have hm : x^6*y^2 ≤ x^4 := by rw [← h1, ← h2]; gcongr
  rw [I, ← moment_zero, current_moment _ _ _ _ _ _ (by positivity) (by positivity),
    band_univ (by positivity) hcut (Or.inl (by norm_num)),
    band_univ (by positivity) hx6 (Or.inl (by norm_num))]
  norm_num only [zero_add, Real.rpow_zero, Real.one_rpow, ENNReal.ofReal_one, mul_one,
    show -(1/3 : ℝ)+1 = 2/3 by norm_num, h1, h2, one_pow]
  have h3 : 0 ≤ (x ^ 4 - x^6*y^2) / (2/3 : ℝ) := by positivity
  have h4 : 0 ≤ (1 - x^4) / (2/3 : ℝ) := by
    apply div_nonneg _ (by norm_num); exact sub_nonneg.mpr (pow_le_one₀ hx.le h.x_le)
  have ha := h.amp_pos; have hb := h.beta_pos
  push_cast
  rw [← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2/3)]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  change ENNReal.ofReal 2 * _ = ENNReal.ofReal 2
  rw [← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  linear_combination current_normalization h.slope_ne

lemma S_univ {x y : ℝ} (h : Parameters x y) : S x y univ = 1 := by
  have hx := h.x_pos; have hy := h.y_pos; have ha := h.amp_pos; have hb := h.beta_pos
  have hcut := h.cut_le
  have hx6 : x ^ 6 ≤ 1 := pow_le_one₀ hx.le h.x_le
  obtain ⟨_,_,h1,h2⟩ := rpow_values hx hy
  have hm : (x^8)⁻¹ ≤ (x^12)⁻¹ * (y^4)⁻¹ := by
    rw [← h1, ← h2]; exact Real.rpow_le_rpow_of_nonpos (by positivity) hcut (by norm_num)
  have hm' : 1 ≤ (x ^ 8)⁻¹ := (one_le_inv₀ (by positivity)).mpr (pow_le_one₀ hx.le h.x_le)
  rw [S, charge_univ, I, current_moment _ _ _ _ _ _ (by positivity) (by positivity),
    band_univ (by positivity) hcut (Or.inr ⟨by positivity, by norm_num⟩),
    band_univ (by positivity) hx6 (Or.inr ⟨by positivity, by norm_num⟩)]
  rw [show (-2:ℝ) + -(1/3) + 1 = -4/3 by norm_num, h1, h2, Real.one_rpow]
  norm_num only [Real.rpow_neg (abs_nonneg _), Real.rpow_two, sq_abs]
  have h3 : 0 ≤ ((x^8)⁻¹ - (x^12)⁻¹ * (y^4)⁻¹) / (-(4/3) : ℝ) :=
    div_nonneg_of_nonpos (by linarith) (by norm_num)
  have h4 : 0 ≤ (1 - (x ^ 8)⁻¹) / (-(4/3) : ℝ) := div_nonneg_of_nonpos (by linarith) (by norm_num)
  rw [← ENNReal.ofReal_mul (show 0 ≤ beta x y / 2 by positivity),
    ← ENNReal.ofReal_mul (show 0 ≤ 128 * (y^3)^3 * x^6 by positivity),
    ← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2/3)]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  change ENNReal.ofReal _ * (ENNReal.ofReal 2 * _) = ENNReal.ofReal 1
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  trans slowMass x y + (y ^ 9)⁻¹ + amplitude x y * middleMass x y + outerMass x
  · unfold beta middleMass outerMass
    field_simp
    ring
  · exact charge_normalization x y

lemma current_no_atom {x y : ℝ} (h : Parameters x y) : I x y {0} = 0 := by
  have hx := h.x_pos; have hy := h.y_pos
  have e : (fun z : ℝ => -z) ⁻¹' {0} = {0} := by ext; simp
  have hn (p a b : ℝ) (h' : 0 ≤ a) : band p a b {0} = 0 := by
    apply band_null_of_disjoint
    rw [Set.disjoint_singleton_left]
    intro hz; exact (not_lt_of_ge h' hz.1)
  simp [I, current, symm_apply _ (measurableSet_singleton _), e, positiveCurrent,
    hn _ _ _ (by positivity : 0 ≤ x^9*y^3), hn _ _ _ (by positivity : 0 ≤ x^6),
    ne_of_gt (show 0 < x^9/y^3 by positivity), ne_of_gt (show 0 < 16*x^9*(y^3)^3 by positivity)]

lemma model_ward {x y : ℝ} (h : Parameters x y) :
    (S x y).withDensity (fun ω => ENNReal.ofReal (ω^2)) = ENNReal.ofReal ((x^6)^2) • I x y :=
  ward (current_no_atom h)

end Kpz.Transport.Scalar
