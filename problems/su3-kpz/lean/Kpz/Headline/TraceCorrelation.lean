import Kpz.Headline.TraceAnchorAverage

/-!
# Spatial testing by multiplication of phases

To estimate an observation localized in momentum, compare the cost of
a fixed product with its cost after adding another independent product.
Subtracting the two costs removes the translation itself. The resulting
functional is stable in the second norm of the translating product.
-/

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology ComplexConjugate

namespace Kpz.Headline.Static.Correlation

open Kpz.Profile Kpz.Profile.Gauge
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Angular.RankOne
open Kpz.Profile.UniformColour.Certificate.Clock

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] {μ : Measure Ω} {ν : Measure Y}
  {f v w : Ω → ℂ} {b δ : ℝ}

def loss (f : Ω → ℂ) (x : Ω) := 1-(f x).re

def total (μ : Measure Ω) (f : Ω → ℂ) := ∫ x, loss f x ∂μ

def value (f w : Ω → ℂ) (x : Ω) := (w x * (1-f x)).re

structure Probe (μ : Measure Ω) (f : Ω → ℂ) (b : ℝ) : Prop where
  measurable : Measurable f
  contractive : ∀ x, ‖f x‖ ≤ 1
  integrable : Integrable (loss f) μ
  bound : total μ f ≤ b

variable (h : Probe μ f b)
include h

lemma Probe.nonnegative (x : Ω) : 0 ≤ loss f x :=
  sub_nonneg.mpr ((Complex.re_le_norm _).trans (h.contractive x))

lemma Probe.square :
    MemLp (1-f) 2 μ ∧ lpNorm (1-f) 2 μ ^ 2 ≤ 2*b := by
  have hm : AEStronglyMeasurable (1-f) μ := (measurable_const.sub h.measurable : Measurable (1-f)).aestronglyMeasurable
  have hi := h.integrable.const_mul 2
  have hb (x : Ω) : ‖(1-f) x‖^2 ≤ 2*loss f x := loss_upper (h.contractive x)
  have hs : Integrable (fun x => ‖(1-f) x‖^2) μ :=
    hi.mono' (hm.aemeasurable.norm.pow_const _).aestronglyMeasurable
      (.of_forall fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hb x)
  have hh := (memLp_two_iff_integrable_sq_norm hm).mpr hs
  refine ⟨hh,?_⟩
  rw [second_norm hh]
  refine (integral_mono hs hi hb).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.bound (by norm_num)

private lemma perturbation (hc : Close μ v w δ) :
    Integrable (value f (v-w)) μ ∧ |∫ x, value f (v-w) x ∂μ| ≤ δ*√(2*b) := by
  obtain ⟨hs,hq⟩ := h.square
  have hi : Integrable (value f (v-w)) μ := (hc.finite.integrable_mul hs).re
  have hj := hc.finite.norm.integrable_mul hs.norm
  let u := fun x => ‖(v-w) x‖ * ‖(1-f) x‖
  have he (x) : ‖value f (v-w) x‖ ≤ u x := by
    rw [value,Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans_eq (norm_mul _ _)
  have hm := Kpz.Experiment.integral_mul_sq_le μ (f := fun x => ‖(v-w) x‖)
    (g := fun x => ‖(1-f) x‖)
    ((memLp_two_iff_integrable_sq_norm hc.finite.aestronglyMeasurable).mp hc.finite)
    ((memLp_two_iff_integrable_sq_norm hs.aestronglyMeasurable).mp hs) hj
  rw [←second_norm hc.finite,←second_norm hs] at hm
  refine ⟨hi,(abs_integral_le_integral_abs).trans ?_⟩
  refine (integral_mono hi.abs hj (fun x => by rw [←Real.norm_eq_abs]; exact he x)).trans ?_
  have hd : 0 ≤ δ := lpNorm_nonneg.trans hc.bound
  refine le_of_sq_le_sq (hm.trans ?_) (by positivity)
  rw [mul_pow,sq_sqrt ((sq_nonneg _).trans hq)]
  exact mul_le_mul (pow_le_pow_left₀ lpNorm_nonneg hc.bound _) hq (sq_nonneg _) (sq_nonneg _)

theorem Probe.project (hc : Close μ v w δ) (hv : Integrable (loss v) μ)
    (hp : Integrable (loss (v*f)) μ) :
    Integrable (value f w) μ ∧
      |(∫ x, value f w x ∂μ) - (total μ (v*f)-total μ v)| ≤ δ*√(2*b) := by
  have he : value f w = (loss (v*f)-loss v)-value f (v-w) := by
    funext x
    simp only [value,loss,Pi.mul_apply,Pi.sub_apply,Complex.mul_re,Complex.sub_re,
      Complex.sub_im,Complex.one_re,Complex.one_im]
    ring
  obtain ⟨hi,hb⟩ := perturbation h hc
  rw [he]
  refine ⟨(hp.sub hv).sub hi,?_⟩
  rw [integral_sub' (hp.sub hv) hi,integral_sub' hp hv,sub_right_comm,
    show (∫ x, loss (v*f) x ∂μ) - (∫ x, loss v x ∂μ) - (total μ (v*f)-total μ v)
      = 0 from sub_self _,zero_sub,abs_neg]
  exact hb

omit h in
def wave (p : Ω → ℝ) (x : ℝ) (y : Ω) := UniformColour.phase (x*p y)

omit h [MeasurableSpace Ω] in
lemma even (p : Ω → ℝ) (x : ℝ) (f : Ω → ℂ) (y : Ω) :
    value f (wave p x) y + value f (wave p (-x)) y = 2*(cos (x*p y)*loss f y) := by
  simp only [value,wave,UniformColour.phase,loss,neg_mul,Complex.ofReal_neg,
    Complex.mul_re,Complex.sub_re,Complex.one_re]
  simp [Complex.exp_re,Complex.exp_im]
  ring

omit h in
theorem symmetrize {p : Ω → ℝ} {q : Y → ℝ} {g : Y → ℂ} {c x : ℝ}
    (he : ∀ u, |u| ≤ |x| → Integrable (value f (wave p u)) μ ∧
      Integrable (value g (wave q u)) ν ∧
        |(∫ y, value f (wave p u) y ∂μ)-(∫ y, value g (wave q u) y ∂ν)| ≤ c) :
    |(∫ y, cos (x*p y)*loss f y ∂μ)-(∫ y, cos (x*q y)*loss g y ∂ν)| ≤ c := by
  obtain ⟨hf₁,hg₁,h₁⟩ := he x le_rfl
  obtain ⟨hf₂,hg₂,h₂⟩ := he (-x) (abs_neg _).le
  have h := (abs_add_le _ _).trans (add_le_add h₁ h₂)
  rw [sub_add_sub_comm,←integral_add hf₁ hf₂,←integral_add hg₁ hg₂] at h
  simp_rw [even,integral_const_mul] at h
  rw [←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  linarith only [h]

end Kpz.Headline.Static.Correlation
