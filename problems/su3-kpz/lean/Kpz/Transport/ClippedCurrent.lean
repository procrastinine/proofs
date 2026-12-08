import Kpz.ZeroMomentum.TwoSided
import Mathlib.MeasureTheory.Integral.Prod

/-! The zero-frequency truncation of the inverse-frequency integral, including atoms at zero. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Kpz.Transport

open Kpz.ZeroMomentum

/-- This convention assigns weight `1/h` to an atom at zero. -/
def clippedInv (h ω : ℝ) : ℝ := (max h |ω|)⁻¹

def clippedCurrent (μ : Measure ℝ) (h : ℝ) : ℝ := ∫ ω, clippedInv h ω ∂μ

lemma clippedInv_nonneg (h ω : ℝ) : 0 ≤ clippedInv h ω :=
  inv_nonneg.mpr ((abs_nonneg ω).trans (le_max_right _ _))

lemma clippedInv_le {h : ℝ} (hh : 0 < h) (ω : ℝ) : clippedInv h ω ≤ h⁻¹ :=
  inv_anti₀ hh (le_max_left _ _)

lemma integrable_clippedInv (μ : Measure ℝ) [IsFiniteMeasure μ] {h : ℝ} (hh : 0 < h) :
    Integrable (clippedInv h) μ := by
  apply (integrable_const h⁻¹).mono'
  · unfold clippedInv; fun_prop
  · exact ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs, abs_of_nonneg (clippedInv_nonneg _ _)]
                                      using clippedInv_le hh ω

lemma mass_div_le_clippedCurrent (μ : Measure ℝ) [IsFiniteMeasure μ] {h : ℝ} (hh : 0 < h) :
    (μ (Icc (-h) h)).toReal / h ≤ clippedCurrent μ h := by
  let S := Icc (-h) h
  have e : ∫ ω in S, clippedInv h ω ∂μ = (μ S).toReal / h := by
    calc ∫ ω in S, clippedInv h ω ∂μ = ∫ _ in S, h⁻¹ ∂μ := by
          apply setIntegral_congr_fun measurableSet_Icc
          intro ω hω
          exact congrArg Inv.inv (max_eq_left (abs_le.mpr hω))
      _ = _ := by rw [setIntegral_const]; rfl
  rw [← e]
  exact setIntegral_le_integral (integrable_clippedInv μ hh) (ae_of_all _ (clippedInv_nonneg h))

lemma tail_le_clippedCurrent (μ : Measure ℝ) [IsFiniteMeasure μ] {h : ℝ} (hh : 0 < h) :
    ∫ ω in {ω : ℝ | h ≤ |ω|}, |ω|⁻¹ ∂μ ≤ clippedCurrent μ h := by
  let S := {ω : ℝ | h ≤ |ω|}
  have e : ∫ ω in S, clippedInv h ω ∂μ = ∫ ω in S, |ω|⁻¹ ∂μ := by
    apply setIntegral_congr_fun (measurableSet_le measurable_const continuous_abs.measurable)
    intro ω hω
    exact congrArg Inv.inv (max_eq_right hω)
  rw [← e]
  exact setIntegral_le_integral (integrable_clippedInv μ hh) (ae_of_all _ (clippedInv_nonneg h))

lemma csharp_le_one (d : ℕ) : csharp d ≤ 1 := by
  unfold csharp
  rw [div_le_iff₀ (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) d, sq_nonneg (d : ℝ)]

variable {c : Consts} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The zero-wavevector capped inverse-frequency integral has a uniform constant-level lower bound. -/
theorem clippedCurrent_zero (X : ChainZero c H) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    csharp c.d / h ^ ((1 : ℝ) / 3) ≤ clippedCurrent (X.I 0) h := by
  letI : IsFiniteMeasure (X.I 0) := ⟨by rw [X.I_univ 0]; simp⟩
  let x := h ^ ((1 : ℝ) / 3)
  have hx : 0 < x := Real.rpow_pos_of_pos hh _
  have hx1 : x ≤ 1 := Real.rpow_le_one hh.le hh1 (by norm_num)
  have hcube : x ^ 3 = h := by
    dsimp [x]
    rw [← Real.rpow_mul_natCast hh.le]; norm_num
  have hm : Psi0 X h / h ≤ clippedCurrent (X.I 0) h := mass_div_le_clippedCurrent _ hh
  have hr : Rbar0 X h ≤ clippedCurrent (X.I 0) h := tail_le_clippedCurrent _ hh
  change csharp c.d / x ≤ _
  by_cases hs : csharp c.d * x ^ 2 ≤ Psi0 X h
  · apply le_trans _ hm
    rw [div_le_div_iff₀ hx hh]
    calc csharp c.d * h = (csharp c.d * x ^ 2) * x := by rw [← hcube]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs hx.le
  have hsmall : Psi0 X h ≤ 2 * csharp c.d := by
    have hxx : x ^ 2 ≤ 1 := by nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hx1)]
    nlinarith [mul_le_mul_of_nonneg_left hxx (csharp_pos c.d).le, csharp_pos c.d, lt_of_not_ge hs]
  have hroot : sqrt (Psi0 X h) ≤ x := by
    apply (Real.sqrt_le_iff).mpr
    have hc : csharp c.d * x ^ 2 ≤ x ^ 2 := mul_le_of_le_one_left (sq_nonneg x) (csharp_le_one c.d)
    exact ⟨hx.le, (le_of_not_ge hs).trans hc⟩
  exact (div_le_div_of_nonneg_left (csharp_pos c.d).le
    (Real.sqrt_pos.mpr (dichotomy_zero_pos X hh)) hroot).trans ((dichotomy_zero X hh hsmall).trans hr)

end Kpz.Transport
