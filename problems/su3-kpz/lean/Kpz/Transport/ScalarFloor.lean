import Kpz.Transport.ScalarModel

/-! # The fast atoms carry the first-moment floor -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Kpz.Transport.Scalar

lemma charge_moment_one (D : ℝ) (μ : Measure ℝ) :
    moment 1 (charge D μ) = ENNReal.ofReal (D^2) * moment (-1) μ := by
  rw [moment, charge, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
    moment, ← lintegral_const_mul _ (by fun_prop)]
  apply lintegral_congr
  intro ω
  simp only [Pi.mul_apply, Real.rpow_one, Real.rpow_neg_one]
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ D^2/ω^2), ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  rcases eq_or_ne ω 0 with rfl | h
  · simp
  · have ha : |ω| ≠ 0 := abs_ne_zero.mpr h
    field_simp
    nlinarith [sq_abs ω]

theorem first_moment_floor {x y : ℝ} (h : Parameters x y) :
    ENNReal.ofReal (16 * x^9) ≤ moment 1 (S x y) := by
  have hx := h.x_pos; have hy := h.y_pos
  rw [S,charge_moment_one,I,current_moment _ _ _ _ _ _ (by positivity) (by positivity)]
  have hf : 0 < 16*x^9*(y^3)^3 := by positivity
  calc ENNReal.ofReal (16*x^9)
      = ENNReal.ofReal ((x^6)^2) * (2 * (ENNReal.ofReal (128*(y^3)^3*x^6) *
        ENNReal.ofReal (|16*x^9*(y^3)^3| ^ (-1:ℝ)))) := by
          rw [abs_of_pos hf,Real.rpow_neg_one,← ENNReal.ofReal_mul (by positivity)]
          change ENNReal.ofReal _ = ENNReal.ofReal _ * (ENNReal.ofReal 2 * _)
          rw [← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp; ring
    _ ≤ _ := by gcongr; exact le_self_add.trans le_self_add |>.trans' le_add_self

/-- The manuscript's first-moment floor expression, extended to real rapidity. -/
def realFloor (d s u D : ℝ) :=
  let W := u^2+(s+1)^2/4
  2*|u| *(s*(s+d)/(d+1))*D^2/(W*Real.sqrt (1+W*(W-1)*D^2))

theorem real_floor_upper {d s : ℝ} (hd : 0 ≤ d) (hs : 1 ≤ s)
    (u x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) : realFloor d s u (x^6) ≤ 16*x^9 := by
  let W := u^2+(s+1)^2/4
  have hW : 1 ≤ W := by dsimp [W]; nlinarith [sq_nonneg u, sq_nonneg (s-1)]
  have hW0 : 0 ≤ W := by linarith
  have hu : u^2 ≤ W := by dsimp [W]; nlinarith [sq_nonneg (s+1)]
  have hg : s*(s+d)/(d+1) ≤ 4*W := by
    dsimp [W]; apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [sq_nonneg u,mul_nonneg (sq_nonneg u) hd,mul_nonneg (sq_nonneg s) hd,
      mul_nonneg (by linarith : 0 ≤ s) hd]
  let Q := 1+W*(W-1)*(x^6)^2
  have hp : 0 ≤ W*(W-1)*(x^6)^2 := by positivity [sub_nonneg.mpr hW]
  have hQ : 0 < Q := by dsimp [Q]; linarith
  have hwd : W*x^6 ≤ 4*Q := by
    dsimp [Q]
    by_cases hw : W ≤ 2
    · have h' := mul_le_mul_of_nonneg_left (pow_le_one₀ hx hx1 (n := 6)) hW0
      linarith
    · nlinarith [sq_nonneg (W*x^6-1),mul_nonneg (mul_nonneg (by linarith : 0 ≤ W-2) hW0) (sq_nonneg (x^6))]
  have hu' : |u| * x^3 ≤ 2*Real.sqrt Q := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith [Real.sq_sqrt hQ.le, mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ x^6),
      show (|u| * x^3)^2 = u^2*x^6 by rw [mul_pow,sq_abs]; ring]
  change 2*|u| *(s*(s+d)/(d+1))*(x^6)^2/(W*Real.sqrt Q) ≤ _
  apply (div_le_iff₀ (show 0 < W * Real.sqrt Q by positivity)).mpr
  calc 2 * |u| * (s*(s+d)/(d+1)) * (x^6)^2 ≤ 2 * |u| * (4*W) * (x^6)^2 := by gcongr
    _ = (8*W*x^9) * (|u| * x^3) := by ring
    _ ≤ (8*W*x^9) * (2*Real.sqrt Q) := by gcongr
    _ = _ := by change _ = 16 * x^9 * (W * Real.sqrt Q); ring

theorem exact_floor_upper {d s : ℕ} (hs : 1 ≤ s) (u k x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hk : Dk k = x^6) : Kpz.floorRHS d s u k ≤ 16*x^9 := by
  change realFloor d s u (Dk k) ≤ _
  rw [hk]; exact real_floor_upper (Nat.cast_nonneg d) (by exact_mod_cast hs) u x hx hx1

end Kpz.Transport.Scalar
