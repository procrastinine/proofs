import Kpz.ThermalPressure.BandReference

/-!
# Absolute moments of thermal boundary coefficients
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


open Set
variable {M A : ℝ} {r p : ℕ} {f : RowIndex d × ℝ → ℝ}

/-- Uniform support and size in the transition region of a width cutoff. -/
structure BandBound (M A : ℝ) (r : ℕ) (f : RowIndex d × ℝ → ℝ) : Prop where
  measurable : Measurable f
  support : ∀ z, width z.1 ∉ Icc (M-1) (2*M+1) → f z = 0
  decay : ∀ z, |f z| ≤ A / (M+|z.2|)^(4+r)

namespace BandBound

theorem moment (h : BandBound M A r f) (hm : 2 ≤ M) (ha : 0 ≤ A) (hp : p ≤ 2+r) :
    Integrable (fun z => |f z| * (M+|z.2|)^p) (rowMeasure d) ∧
    (∫ z, |f z| * (M+|z.2|)^p ∂rowMeasure d) ≤ (3*d*π)*A / M^(2+r-p) := by
  have hm' : 0 < M := by linarith
  have hf : Measurable (fun z => |f z| * (M+|z.2|)^p) := h.measurable.abs.mul ((measurable_const (a:=M) |>.add measurable_snd.abs).pow_const p)
  have hi := support_bound (d:=d) (M:=M) (by linarith) hm'
    (by positivity : 0 ≤ A / M^(2+r-p)) hf
    (fun z hz => by rw [h.support z hz,abs_zero,zero_mul]) (fun z => ?_)
  · refine ⟨hi.1,(integral_mono hi.1 hi.1.abs (fun z => le_abs_self _)).trans (hi.2.trans_eq ?_)⟩
    field_simp
  · let X := M+|z.2|
    have hx : M ≤ X := le_add_of_nonneg_right (abs_nonneg _)
    have hx' : 0 < X := hm'.trans_le hx
    change |(|f z| * X^p)| ≤ A / M^(2+r-p) * (1/X^2)
    rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hx'.le _))]
    refine (mul_le_mul_of_nonneg_right (h.decay z) (pow_nonneg hx'.le p)).trans ?_
    calc
      A / X^(4+r) * X^p = A / X^(2+r-p) * (1/X^2) := by
        rw [pow_sub₀ _ hx'.ne' hp,pow_add,pow_add]
        field_simp
      _ ≤ _ := by gcongr

theorem mass (h : BandBound M A r f) (hm : 2 ≤ M) (ha : 0 ≤ A) :
    Integrable f (rowMeasure d) ∧
    (∫ z, |f z| ∂rowMeasure d) ≤ (3*d*π)*A / M^(2+r) := by
  have he := h.moment hm ha (p:=0) (Nat.zero_le _)
  simp only [pow_zero,mul_one,Nat.sub_zero] at he
  exact ⟨he.1.mono' h.measurable.aestronglyMeasurable
    (.of_forall fun z => by simp only [Real.norm_eq_abs,le_refl]),he.2⟩

end BandBound

variable {F P : Family d} {J : ℂ}

def bandDensity (P F : Family d) (r : ℕ) (C : Cutoff) (M : ℝ) (z : RowIndex d × ℝ) :=
  (bandWeight P F r C M z.1 z.2).re

lemma bandWeight_measurable (hp : SmoothAxis P) (hf : SmoothAxis F)
    (r : ℕ) (C : Cutoff) (M : ℝ) :
    Measurable (fun z : RowIndex d × ℝ => bandWeight P F r C M z.1 z.2) := by
  apply measurable_from_prod_countable_right
  intro i
  apply Continuous.measurable
  simp only [bandWeight,edgeWeight_apply,Pi.mul_apply,Pi.sub_apply,Pi.one_apply]
  exact continuous_const.mul ((continuous_const.mul ((continuous_const.sub (hp.side _)).mul
    ((hf.jet r).side _))).add (continuous_const.mul ((continuous_const.sub (hp.side _)).mul
    ((hf.jet r).side _))))

lemma WeightLaw.envelope (h : WeightLaw P F r J) (C : Cutoff) :
    ∃ D : ℝ, 0 < D ∧ ∀ M : ℝ, 2 ≤ M →
      BandBound M D r (bandDensity P F r C M) ∧
      BandBound M (D/M) r (fun z => bandDensity P F r C M z -
        (J * bandWeight priorWeight greenFamily r C M z.1 z.2).re) := by
  obtain ⟨A,hA,hb⟩ := h.band C
  refine ⟨A+1,by positivity,fun M hm => ?_⟩
  have hm' : 0 < M := by linarith
  have ht := bandWeight_measurable h.regular h.smooth r C M
  have hg := bandWeight_measurable (P:=priorWeight (d:=d)) (fun i _ => analyticAt_const)
    (green_regular d) r C M
  have he : Measurable (bandDensity P F r C M) := Complex.continuous_re.measurable.comp ht
  refine ⟨⟨he,fun z hz => ?_,fun z => ?_⟩,⟨he.sub (Complex.continuous_re.measurable.comp
    (measurable_const.mul hg)),fun z hz => ?_,fun z => ?_⟩⟩
  · rw [bandDensity,bandWeight_zero _ _ _ _ hm' hz,Complex.zero_re]
  · exact ((Complex.abs_re_le_norm _).trans (hb M hm z.1 z.2).1).trans
      (div_le_div_of_nonneg_right (by linarith) (by positivity))
  · rw [bandDensity,bandWeight_zero _ _ _ _ hm' hz,bandWeight_zero _ _ _ _ hm' hz,mul_zero,
      sub_self]
  · rw [bandDensity,← Complex.sub_re, div_right_comm, le_div_iff₀' hm']
    exact ((mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hm'.le).trans
      (hb M hm z.1 z.2).2).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))

end Kpz.ThermalPressure
