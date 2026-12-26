import Kpz.ThermalPressure.BandPhase
import Kpz.ThermalPressure.BallDyadic
import Kpz.ThermalPressure.SampledPhase

/-!
# Loss and phase of a band approximation on small balls

The mean square increments of the rows over the balls of momenta determine
the loss of a band approximation, and the error made when the coefficients
of its phase are changed. Both are of the order of the cube of the radius,
up to a power of the logarithm.
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open Kpz.ThermalState.Fusion Kpz.ThermalPressure.Ball
open scoped Topology

namespace Kpz.ThermalPressure

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Unit phases whose increments over the balls `n ≤ r` have a mean square of order `r³`. -/
structure BallBound (μ : Measure Ω) (n : Ω → ℝ) (G : RowIndex d → Ω → ℂ → ℂ) (C : ℝ) : Prop where
  pos : 0 < C
  unit : ∀ i w (u : ℝ), ‖G i w u‖ = 1
  measurable : Measurable fun z : Ω × (RowIndex d × ℝ) => G z.2.1 z.1 z.2.2
  radius : Measurable n
  increment : ∀ i (u : ℝ) {r : ℝ}, 0 < r → r ≤ 1/2 →
    (∫ w in {w | n w ≤ r}, ‖1 - G i w u‖^2 ∂μ) ≤
      C*r^3*scaleLog r^10*(width i*(width i+|u|))^2

namespace BallBound

variable {μ : Measure Ω} [IsFiniteMeasure μ] {n : Ω → ℝ} {G : RowIndex d → Ω → ℂ → ℂ}
  {C M A r : ℝ} {j : ℕ} {f : RowIndex d × ℝ → ℝ}

omit [IsFiniteMeasure μ] in
lemma cube_nonneg (h : BallBound μ n G C) (hr : 0 < r) (h₁ : r ≤ 1/2) :
    0 ≤ C*r^3*scaleLog r^10 := by
  have h₂ := scaleLog_one hr (by linarith : r ≤ 1)
  have := h.pos
  positivity

omit [IsFiniteMeasure μ] in
lemma increment_measurable (h : BallBound μ n G C) (i : RowIndex d) (u : ℝ) :
    Measurable fun w => G i w u :=
  h.measurable.comp (measurable_id.prodMk (measurable_const (a := (i,u))))

lemma increment_integrable (h : BallBound μ n G C) (i : RowIndex d) (u : ℝ) (s : Set Ω) :
    IntegrableOn (fun w => ‖1 - G i w u‖^2) s μ := by
  refine (integrable_const (4:ℝ)).mono' ((measurable_const.sub
    (h.increment_measurable i u)).norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun w => ?_)
  have h₁ := norm_sub_le (1:ℂ) (G i w u)
  rw [norm_one,h.unit] at h₁
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [norm_nonneg (1 - G i w u)]

/-- The mean of the square of the phase of a band approximation. -/
theorem second (h : BallBound μ n G C) (hf : BandBound M A j f) (hM : 2 ≤ M) (hA : 0 < A)
    (hr : 0 < r) (h₁ : r ≤ 1/2) :
    IntegrableOn (fun w => Cut.weighted (rowMeasure d) f (RowSum.angle G) w^2)
      {w | n w ≤ r} μ ∧
    (∫ w in {w | n w ≤ r}, Cut.weighted (rowMeasure d) f (RowSum.angle G) w^2 ∂μ) ≤
      (27*(d+1)*π*A/M^j)^2*(C*r^3*scaleLog r^10) := by
  have hc := h.cube_nonneg hr h₁
  have hs := hf.second (μ := μ.restrict {w | n w ≤ r}) (g := RowSum.angle G)
    (E := √(C*r^3*scaleLog r^10)) hM hA (RowSum.phase_measurable h.measurable)
    (RowSum.angle_unit h.unit) (ae_of_all _ fun x => ?_)
  · refine ⟨hs.1,hs.2.trans_eq ?_⟩
    rw [show 27*((d:ℝ)+1)*π*A*√(C*r^3*scaleLog r^10)/M^j =
      27*(d+1)*π*A/M^j*√(C*r^3*scaleLog r^10) by ring,mul_pow,Real.sq_sqrt hc]
  · rw [Real.sq_sqrt hc]
    refine le_trans ?_ (h.increment x.1 x.2 hr h₁)
    refine integral_mono_of_nonneg (ae_of_all _ fun w => sq_nonneg _)
      (h.increment_integrable x.1 x.2 _) (ae_of_all _ fun w => ?_)
    dsimp only
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have h₂ : RowSum.angle G w x = -(1 - G x.1 w x.2).im := by
      rw [Complex.sub_im,Complex.one_im]; unfold RowSum.angle; ring
    rw [h₂,abs_neg]
    exact Complex.abs_im_le_norm _

omit [IsFiniteMeasure μ] in
lemma loss_increment (h : BallBound μ n G C) (w : Ω) (x : RowIndex d × ℝ) :
    RowSum.lossAt G w x = ‖1 - G x.1 w x.2‖^2/2 := by
  have h₁ := h.unit x.1 w x.2
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_one,Complex.normSq_eq_norm_sq,h₁,one_mul,
    Complex.conj_re]
  unfold RowSum.lossAt
  ring

/-- The mean loss of a band approximation. -/
theorem loss (h : BallBound μ n G C) (hf : BandBound M A j f) (hM : 2 ≤ M) (hA : 0 < A)
    (hr : 0 < r) (h₁ : r ≤ 1/2) :
    IntegrableOn (Cut.weighted (rowMeasure d) (fun x => |f x|) (RowSum.lossAt G))
      {w | n w ≤ r} μ ∧
    (∫ w in {w | n w ≤ r}, Cut.weighted (rowMeasure d) (fun x => |f x|) (RowSum.lossAt G) w ∂μ) ≤
      (122*d*π*A*M^2/M^j)*(C*r^3*scaleLog r^10) := by
  have hM₀ : 0 < M := by linarith
  have hc := h.cube_nonneg hr h₁
  obtain ⟨hi,hm⟩ := hf.moment hM hA.le (p := 2) (by omega)
  obtain ⟨h₂,h₃,h₄⟩ := weighted_mean (μ := μ.restrict {w | n w ≤ r}) (g := RowSum.lossAt G)
    (A := 2) (hf.mass hM hA.le).1.abs (RowSum.lossAt_measurable h.measurable) (fun w z => by
      rw [abs_of_nonneg (RowSum.lossAt_bounds h.unit w z).1]
      exact (RowSum.lossAt_bounds h.unit w z).2)
  refine ⟨h₂,?_⟩
  rw [h₃]
  have h₅ : ∀ x, |f x| * (∫ w in {w | n w ≤ r}, RowSum.lossAt G w x ∂μ) ≤
      81/2*M^2*(C*r^3*scaleLog r^10)*(|f x| * (M+|x.2|)^2) := by
    intro x
    by_cases hx : f x = 0
    · simp [hx]
    have he : width x.1 ∈ Set.Icc (M-1) (2*M+1) := by
      by_contra hn
      exact hx (hf.support x hn)
    have hu : width x.1 ≤ 3*M := by linarith [he.2]
    have hu' : width x.1 + |x.2| ≤ 3*(M+|x.2|) := by linarith [abs_nonneg x.2]
    have hs := (width_pos x.1).le
    have h₆ : (∫ w in {w | n w ≤ r}, RowSum.lossAt G w x ∂μ) ≤
        (C*r^3*scaleLog r^10)*(3*M*(3*(M+|x.2|)))^2/2 := by
      simp only [h.loss_increment]
      rw [integral_div]
      refine div_le_div_of_nonneg_right ((h.increment x.1 x.2 hr h₁).trans ?_) zero_le_two
      gcongr
    calc _ ≤ |f x| * ((C*r^3*scaleLog r^10)*(3*M*(3*(M+|x.2|)))^2/2) :=
          mul_le_mul_of_nonneg_left h₆ (abs_nonneg _)
      _ = _ := by ring
  refine (integral_mono h₄ (hi.const_mul _) h₅).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans ?_
  have h₆ : 2+j-2 = j := by omega
  rw [h₆]
  have h₇ : 81/2*M^2*(C*r^3*scaleLog r^10)*(3*d*π*A/M^j) =
      121.5*(d*π*A*M^2/M^j*(C*r^3*scaleLog r^10)) := by ring
  have h₈ : (122*d*π*A*M^2/M^j)*(C*r^3*scaleLog r^10) =
      122*(d*π*A*M^2/M^j*(C*r^3*scaleLog r^10)) := by ring
  rw [h₇,h₈]
  have h₉ : 0 ≤ d*π*A*M^2/M^j*(C*r^3*scaleLog r^10) := by positivity
  linarith

end BallBound

lemma cos_gap (p q : ℝ) {l : ℝ} (hl : 0 < l) :
    |cos p - cos q| ≤ (l*(p-q)^2 + (p+q)^2/l)/4 := by
  have h₁ : |cos p - cos q| ≤ |p+q| * |p-q|/2 := by
    rw [Real.cos_sub_cos,abs_mul,abs_mul]
    have h₂ := Real.abs_sin_le_abs (x := (p+q)/2)
    have h₃ := Real.abs_sin_le_abs (x := (p-q)/2)
    rw [abs_div,abs_two] at h₂ h₃
    have h₄ := mul_le_mul h₂ h₃ (abs_nonneg _) (by positivity)
    have h₅ : |(-2:ℝ)| = 2 := by norm_num
    rw [h₅]
    linarith
  refine h₁.trans ?_
  have h₂ : 0 ≤ (l * |p-q| - |p+q|)^2/l := by positivity
  have h₃ : (l * |p-q| - |p+q|)^2/l = l*(p-q)^2 + (p+q)^2/l - 2*(|p+q| * |p-q|) := by
    rw [← sq_abs (p-q),← sq_abs (p+q)]
    field_simp
    ring
  rw [h₃] at h₂
  linarith

/-- The mean difference of two cosines, from the mean squares of the difference and of the sum of
the phases. -/
theorem cos_mean {μ : Measure Ω} {p q : Ω → ℝ} {s : Set Ω} {a b T : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h₁ : IntegrableOn (fun w => (p w - q w)^2) s μ) (h₂ : ∫ w in s, (p w - q w)^2 ∂μ ≤ a^2*T)
    (h₃ : IntegrableOn (fun w => (p w + q w)^2) s μ) (h₄ : ∫ w in s, (p w + q w)^2 ∂μ ≤ b^2*T) :
    ∫ w in s, |cos (p w) - cos (q w)| ∂μ ≤ a*b*T/2 := by
  have h₅ : ∫ w in s, |cos (p w) - cos (q w)| ∂μ ≤
      ∫ w in s, (b/a*(p w - q w)^2 + (p w + q w)^2/(b/a))/4 ∂μ := by
    refine integral_mono_of_nonneg (ae_of_all _ fun w => abs_nonneg _)
      (((h₁.const_mul _).add (h₃.div_const _)).div_const 4)
      (ae_of_all _ fun w => cos_gap _ _ (div_pos hb ha))
  refine h₅.trans ?_
  rw [integral_div,integral_add (h₁.const_mul _) (h₃.div_const _),integral_const_mul,integral_div]
  have h₆ : b/a*(a^2*T) = a*b*T := by field_simp
  have h₇ : b^2*T/(b/a) = a*b*T := by field_simp
  have h₈ := mul_le_mul_of_nonneg_left h₂ (div_pos hb ha).le
  have h₉ := div_le_div_of_nonneg_right h₄ (div_pos hb ha).le
  rw [h₆] at h₈
  rw [h₇] at h₉
  linarith

end Kpz.ThermalPressure
