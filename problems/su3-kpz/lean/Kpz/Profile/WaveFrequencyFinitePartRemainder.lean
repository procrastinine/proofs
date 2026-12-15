import Kpz.Profile.WaveFrequencyFinitePartPairing

/-!
# From a spin expansion to an integrable bound

A frequency argument `t` corresponds to spatial momentum `|t|^(2/3)`.
After this change of variable, a spin error of order strictly above
three gives a frequency error of order strictly above two. Boundedness
of a characteristic function controls the part outside the expansion.
-/

noncomputable section

open MeasureTheory Real Filter Asymptotics SchwartzMap
open scoped Topology

namespace Kpz.Profile.Frequency.FinitePart

variable {μ : Measure ℝ} {F : ℝ → ℝ} {A ε : ℝ}

private theorem approach : Tendsto (fun t : ℝ => |t|^(2/3:ℝ)) (𝓝 0) (𝓝 0) := by
  have h : Continuous (fun t : ℝ => |t|^(2/3:ℝ)) := by fun_prop
  simpa only [abs_zero,Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)] using h.tendsto 0

theorem defect_small
    (hμ : ∀ t : ℝ, charFun μ t = (F (|t|^(2/3:ℝ)) : ℂ))
    (hF : (fun k => 1 - F k - A*k^2) =o[𝓝 0] (fun k => k^3)) :
    defect μ A =o[𝓝 0] (fun t => t^2) := by
  apply isLittleO_iff.mpr
  intro c hc
  filter_upwards [approach.eventually (hF.bound hc)] with t ht
  rw [defect,hμ,Complex.ofReal_re]
  rw [← Real.rpow_mul_natCast (abs_nonneg _) _ 2,
    ← Real.rpow_mul_natCast (abs_nonneg _) _ 3,
    show (2/3:ℝ)*(2:ℕ) = 4/3 by norm_num,
    show (2/3:ℝ)*(3:ℕ) = 2 by norm_num,Real.rpow_two,sq_abs] at ht
  exact ht

theorem defect_power
    (hμ : ∀ t : ℝ, charFun μ t = (F (|t|^(2/3:ℝ)) : ℂ))
    (hF : (fun k => 1 - F k - A*k^2) =O[𝓝 0] (fun k => |k|^(3+ε))) :
    defect μ A =O[𝓝 0] (fun t => |t|^(2+2*ε/3)) := by
  obtain ⟨c,h⟩ := isBigO_iff.mp hF
  refine isBigO_iff.mpr ⟨c,?_⟩
  filter_upwards [approach.eventually h] with t ht
  rw [defect,hμ,Complex.ofReal_re]
  rw [← Real.rpow_mul_natCast (abs_nonneg _) _ 2,
    show (2/3:ℝ)*(2:ℕ) = 4/3 by norm_num,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) (2/3:ℝ)),
    ← Real.rpow_mul (abs_nonneg _),
    show (2/3:ℝ)*(3+ε) = 2+2*ε/3 by ring] at ht
  exact ht

variable [IsProbabilityMeasure μ]

theorem defect_bound {p : ℝ} (hp : 2 ≤ p)
    (h : defect μ A =O[𝓝 0] (fun t => |t|^p)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |defect μ A t| ≤ C * |t|^p := by
  obtain ⟨c,hc,h⟩ := h.exists_pos
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.mp h.bound
  refine ⟨c + 2*δ^(-p) + |A| * δ^(4/3-p),by positivity,fun t => ?_⟩
  rcases lt_or_ge |t| δ with ht|ht
  · have hle := hball (y := t) (by simpa only [Real.dist_eq,sub_zero] using ht)
    rw [Real.norm_eq_abs,Real.norm_of_nonneg (by positivity)] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
      (by positivity))
  · have ht₀ : 0 < |t| := hδ.trans_le ht
    have hχ : |1 - (charFun μ t).re| ≤ 2 := by
      simpa only [Complex.sub_re,Complex.one_re] using
        (Complex.abs_re_le_norm (1-charFun μ t)).trans norm_one_sub_charFun_le_two
    have h₁ : 1 ≤ δ^(-p) * |t|^p := by
      calc
        1 = |t|^(-p) * |t|^p := by rw [← Real.rpow_add ht₀,neg_add_cancel,Real.rpow_zero]
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hδ ht (by linarith))
          (by positivity)
    have h₂ : |t|^(4/3:ℝ) ≤ δ^(4/3-p) * |t|^p := by
      calc
        _ = |t|^(4/3-p) * |t|^p := by rw [← Real.rpow_add ht₀,sub_add_cancel]
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hδ ht (by linarith))
          (by positivity)
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
    linarith only [hχ,h₁,mul_le_mul_of_nonneg_left h₂ (abs_nonneg A),
      show 0 ≤ c * |t|^p by positivity]

theorem integral_power {p : ℝ} (hp : 2 ≤ p)
    (h : defect μ A =O[𝓝 0] (fun t => |t|^p)) (g : 𝓢(ℝ,ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ,
      |∫ ξ, g ξ * defect μ A (r*(2*π*ξ))| ≤ C * |r|^p :=
  integrate_power (by linarith) (defect_bound hp h) g

theorem integral_small (h : defect μ A =o[𝓝 0] (fun t => t^2)) (g : 𝓢(ℝ,ℝ)) :
    Tendsto (fun r : ℝ => (∫ ξ, g ξ * defect μ A (r*(2*π*ξ))) / r^2)
      (𝓝 0) (𝓝 0) := by
  obtain ⟨c,hc,hg⟩ := defect_bound (p := 2) le_rfl
    (show defect μ A =O[𝓝 0] (fun t => |t|^(2:ℝ)) by
      simpa only [Real.rpow_two,sq_abs] using h.isBigO)
  have hb := (integrable_moment g (show (0:ℝ) ≤ 2 by norm_num)).const_mul c
  let P (r ξ : ℝ) := (g ξ * defect μ A (r*(2*π*ξ))) / r^2
  have hlim : Tendsto (fun r => ∫ ξ, P r ξ) (𝓝 0) (𝓝 (∫ _ : ℝ, (0:ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun ξ => c * (|g ξ| * |2*π*ξ|^(2:ℝ))) _ _ hb
    · filter_upwards with ξ
      have hh := (h.tendsto_div_nhds_zero.comp
        (show Tendsto (fun r : ℝ => r*(2*π*ξ)) (𝓝 0) (𝓝 0) from
          by simpa only [zero_mul] using
            (show Tendsto (fun y : ℝ => y) (𝓝 0) (𝓝 0) from tendsto_id).mul_const (2*π*ξ))).const_mul
              (g ξ * (2*π*ξ)^2)
      rw [mul_zero] at hh
      apply hh.congr'
      filter_upwards with r
      by_cases hr : r = 0
      · simp [P,hr]
      by_cases ht : ξ = 0
      · simp [P,ht,defect,Real.zero_rpow (by norm_num : (4/3:ℝ) ≠ 0)]
      simp only [Function.comp_apply,P]
      field_simp
    · exact .of_forall fun r => by unfold P defect; fun_prop
    · filter_upwards with r
      filter_upwards with ξ
      unfold P
      by_cases hr : r = 0
      · simp only [hr,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
          div_zero,norm_zero]
        positivity
      rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (sq_pos_of_ne_zero hr)]
      apply (div_le_iff₀ (sq_pos_of_ne_zero hr)).mpr
      apply (mul_le_mul_of_nonneg_left (hg _) (abs_nonneg _)).trans_eq
      simp only [Real.rpow_two,sq_abs,mul_pow]
      ring
  simpa only [P,integral_div,integral_zero] using hlim

end Kpz.Profile.Frequency.FinitePart
