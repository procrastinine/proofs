module

public import Kpz.Profile.WaveUniformComparison
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Comparing the phase differences on the cut measure

The individual unit phases need not be square integrable. We take
second norms only of their differences. Truncating the difference
of two real exponents at one still controls the squared distance
between the complex phases.
-/

@[expose] public section

noncomputable section

open Real Set Filter
open scoped Topology

namespace Kpz.Profile.UniformColour

open MeasureTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

def phase (t : ℝ) : ℂ := Complex.exp (Complex.I * t)

lemma phase_bound (x y : ℝ) : ‖phase x - phase y‖^2 ≤ 4 * min 1 |x-y| := by
  have hr : ‖phase x - phase y‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [phase,phase,Complex.norm_exp_I_mul_ofReal,Complex.norm_exp_I_mul_ofReal]
    norm_num
  have ht : ‖phase x - phase y‖ ≤ |x-y| := by
    have he : phase x - phase y = (phase (x-y)-1)*phase y := by
      rw [phase,phase,phase,Complex.ofReal_sub,mul_sub,Complex.exp_sub,sub_mul,one_mul,
        div_mul_cancel₀ _ (Complex.exp_ne_zero _)]
    rw [he,norm_mul,show ‖phase y‖ = 1 from Complex.norm_exp_I_mul_ofReal y,mul_one,← Real.norm_eq_abs]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  rcases le_total 1 |x-y| with he|he
  · rw [min_eq_left he]
    nlinarith [norm_nonneg (phase x - phase y)]
  rw [min_eq_right he]
  nlinarith [norm_nonneg (phase x - phase y)]

lemma lp_variation {f g k : Ω → ℂ} (hg : MemLp (f-g) 2 ν) (hk : MemLp (f-k) 2 ν) :
    |lpNorm (f-g) 2 ν - lpNorm (f-k) 2 ν| ≤ lpNorm (g-k) 2 ν := by
  have h₁ := lpNorm_le_lpNorm_add_lpNorm_sub (f:=f-g) hk (by norm_num)
  have h₂ := lpNorm_le_lpNorm_add_lpNorm_sub' (f:=f-k) hg (by norm_num)
  rw [sub_sub_sub_cancel_left] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith

lemma lp_phase_distance {u v : Ω → ℝ} {E : Ω → ℝ}
    (hm : MemLp (phase ∘ u - phase ∘ v) 2 ν) (he : Integrable E ν)
    (hb : ∀ᵐ x ∂ν, min 1 |u x - v x| ≤ E x) :
    lpNorm (phase ∘ u - phase ∘ v) 2 ν ≤ 2 * √(∫ x, E x ∂ν) := by
  have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have h := integral_mono_ae hi (he.const_mul 4) (hb.mono fun x hx =>
    (phase_bound _ _).trans (mul_le_mul_of_nonneg_left hx (by norm_num)))
  rw [integral_const_mul] at h
  have hs := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul (by norm_num),show Real.sqrt 4 = 2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)],Real.sqrt_eq_rpow] at hs
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hm.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,one_div] using hs

lemma sqrt_derivative_error {d : ℕ} {h C p : ℝ} (hc : 0 < C) (hd : 1 ≤ d)
    (hh : 0 < h) (hu : h ≤ 1) :
    √(C * (d*h)^(1/2:ℝ) * log (2*d/h)^p) = √C * derivativeError (p/2) d h := by
  have h₀ : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have h₁ : 0 ≤ log (2*d/h) := Real.log_nonneg ((one_le_div hh).mpr (by linarith))
  rw [Real.sqrt_mul (by positivity),Real.sqrt_mul hc.le,
    Real.sqrt_eq_rpow ((d*h)^(1/2:ℝ)),Real.sqrt_eq_rpow (log (2*d/h)^p),
    ← Real.rpow_mul (by positivity),← Real.rpow_mul h₁,derivativeError,
    show (1/2:ℝ)*(1/2)=1/4 by norm_num,show p*(1/2)=p/2 by ring,mul_assoc]

/-- A momentum process with the frequency at the origin on its cut measure. -/
structure Cut (Ω : Type*) [MeasurableSpace Ω] where
  ν : Measure Ω
  p : ℝ → Ω → ℝ
  ω : Ω → ℝ

namespace Cut

variable (D : Cut Ω)

def slope (h : ℝ) (x : Ω) := (D.p h x - D.p 0 x)/h

def space (x : ℝ) (s : Ω) : ℂ := phase (x*D.p 0 s)

def shifted (h : ℝ) := phase ∘ D.slope h

def velocity := phase ∘ D.ω

def norm (h x : ℝ) := lpNorm (D.space x-D.shifted h) 2 D.ν

def limitNorm (x : ℝ) := lpNorm (D.space x-D.velocity) 2 D.ν

def Finite : Prop :=
  (∀ x, MemLp (D.space x-D.velocity) 2 D.ν) ∧
  (∀ h : ℝ, 0 < h → h ≤ 1 → ∀ x, MemLp (D.space x-D.shifted h) 2 D.ν)

lemma variation (hf : D.Finite) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) {E : Ω → ℝ}
    (he : Integrable E D.ν)
    (hb : ∀ᵐ x ∂D.ν, min 1 |D.slope a x - D.ω x| ≤ E x) (x : ℝ) :
    |D.norm a x - D.limitNorm x| ≤ 2 * √(∫ x, E x ∂D.ν) := by
  have h₁ := hf.1 x
  have h₂ := hf.2 a ha ha' x
  have ht := h₁.sub h₂
  rw [sub_sub_sub_cancel_left] at ht
  exact (lp_variation h₂ h₁).trans (lp_phase_distance ht he hb)

end Cut

variable {S : ℕ → Type*} [∀ d, MeasurableSpace (S d)]

/-- The integrated first-moment estimate on all smaller steps is phrased
using a measurable majorant, so no measurability issue about an uncountable
supremum is needed. -/
def DerivativeEstimate (D : ∀ d, Cut (S d)) : Prop :=
  ∃ C p : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop, ∀ h : ℝ, 0 < h → h ≤ 1/(16*d) →
    ∃ E : S d → ℝ, Integrable E (D d).ν ∧
      (∀ a : ℝ, 0 < a → a ≤ h → ∀ᵐ x ∂(D d).ν, min 1 |(D d).slope a x - (D d).ω x| ≤ E x) ∧
      (∫ x, E x ∂(D d).ν) ≤ C * (d*h)^(1/2:ℝ) * log (2*d/h)^p

def BetweenEstimate (D : ∀ d, Cut (S d)) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop, ∀ h H : ℝ, 0 < h → h ≤ H → H ≤ 1 →
    lpNorm ((D d).shifted h - (D d).shifted H) 2 (D d).ν ≤
      C * (upperError H + comparisonError d h)

def IteratedLimit (D : ∀ d, Cut (S d)) (Z : ℝ → ℝ) : Prop :=
  ∀ K : Set ℝ, IsCompact K → ∀ ε > 0, ∀ᶠ H in 𝓝[>] (0:ℝ),
    ∀ᶠ d : ℕ in atTop, ∀ x ∈ K, |Z x - (D d).norm H x| < ε

theorem widths_of_cuts {D : ∀ d, Cut (S d)} {Z : ℝ → ℝ}
    (hf : ∀ᶠ d in atTop, (D d).Finite) (hi : IteratedLimit D Z)
    (hb : BetweenEstimate D) (hd : DerivativeEstimate D) :
    Widths (fun d => (D d).norm) (fun d => (D d).limitNorm) Z := by
  refine ⟨hi,?_,?_⟩
  · obtain ⟨C,hC,hb⟩ := hb
    refine ⟨C,hC,?_⟩
    filter_upwards [hf,hb] with d hf' hb'
    intro h H hh hH hH' x
    have hs := lp_variation (hf'.2 H (hh.trans_le hH) hH' x) (hf'.2 h hh (hH.trans hH') x)
    rw [lpNorm_sub_comm ((D d).shifted H) ((D d).shifted h)] at hs
    exact hs.trans (hb' h H hh hH hH')
  obtain ⟨C,p,hC,hd⟩ := hd
  refine ⟨2*√C,p/2,by positivity,?_⟩
  filter_upwards [hf,hd,eventually_ge_atTop 1] with d hf' hd' hd₁
  intro h hh hu a ha ha' x
  have h₁ : h ≤ 1 := by
    have h₀ : 1 ≤ (d:ℝ) := by exact_mod_cast hd₁
    exact hu.trans ((div_le_one (by positivity)).mpr (by linarith))
  obtain ⟨E,he,hb',he'⟩ := hd' h hh hu
  refine ((D d).variation hf' ha (ha'.trans h₁) he (hb' a ha ha') x).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt he').trans_eq
    (sqrt_derivative_error hC hd₁ hh h₁)) (by norm_num)

end Kpz.Profile.UniformColour
