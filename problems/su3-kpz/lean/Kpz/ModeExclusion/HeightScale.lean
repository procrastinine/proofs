import Kpz.ModeExclusion.SpatialBrownian
import Kpz.ModeExclusion.SumTest

/-!
# A stationary height viewed in moving coordinates

For a height H we observe increments of spatial width a, with time
measured in units of τ and a fixed drift w in the new coordinates.
Only three anchored heights are needed from the fixed-point scaling law.
-/
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal RealInnerProductSpace

namespace Kpz.ModeExclusion

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → ℝ → ℝ} {x y δ η : ℝ}

namespace Height

variable {H : ℝ → Ω → ℝ → ℝ} {a τ w t : ℝ}


/-- An initial increment and the two endpoints of a later increment,
all measured from the same initial height. -/
def anchored (H : ℝ → Ω → ℝ → ℝ) (t x y a : ℝ) (ω : Ω) : ℝ × ℝ × ℝ :=
  (H t ω x - H 0 ω y,H t ω (x+a) - H 0 ω y,H 0 ω (y+a) - H 0 ω y)

def width (t : ℝ) := t^(2/3:ℝ)

lemma width_pos (ht : 0 < t) : 0 < width t := Real.rpow_pos_of_pos ht _

/-- The one-time law is Brownian. For two times, translating the
anchor and rescaling all coordinates gives the law at unit time. -/
structure Scaling (μ : Measure Ω) (H : ℝ → Ω → ℝ → ℝ) : Prop where
  brownian : ∀ t : ℝ, 0 ≤ t → SpatialBrownian μ (H t)
  scale : ∀ t : ℝ, 0 < t → ∀ x y a : ℝ, 0 < a →
    IdentDistrib (anchored H t x y a)
      (fun ω => Real.sqrt (width t) •
        anchored H 1 ((x-y)*(width t)⁻¹) 0 (a*(width t)⁻¹) ω) μ μ

def slope (H : ℝ → Ω → ℝ → ℝ) (a τ w : ℝ) : Process Ω :=
  fun t x => increment (H (τ*t)) (a*(x-w*t)) a

def pair (H : ℝ → Ω → ℝ → ℝ) (t x y a : ℝ) (ω : Ω) :=
  (increment (H t) x a ω,increment (H 0) y a ω)

def unitKernel (μ : Measure Ω) (H : ℝ → Ω → ℝ → ℝ) : Kernel :=
  fun δ x => ∫ ω, square 1 (increment (H 1) x δ ω) * square 1 (increment (H 0) 0 δ ω) ∂μ

private def extract (a : ℝ) (z : ℝ × ℝ × ℝ) :=
  ((Real.sqrt (2*a))⁻¹ * (z.2.1-z.1),(Real.sqrt (2*a))⁻¹ * z.2.2)

omit [MeasurableSpace Ω] in
private lemma extract_pair (H : ℝ → Ω → ℝ → ℝ) (t x y a : ℝ) :
    extract a ∘ anchored H t x y a = pair H t x y a := by
  funext ω
  simp only [Function.comp_apply,extract,anchored,pair,increment,sub_sub_sub_cancel_right]

private lemma extract_scaled {u : ℝ} (hu : 0 < u) (a : ℝ) (z : ℝ × ℝ × ℝ) :
    extract a (Real.sqrt u • z) = extract (a*u⁻¹) z := by
  have h : (Real.sqrt (2*(a*u⁻¹)))⁻¹ = (Real.sqrt (2*a))⁻¹ * Real.sqrt u := by
    rw [← mul_assoc,← div_eq_mul_inv,Real.sqrt_div' _ hu.le,inv_div,div_eq_mul_inv,mul_comm]
  simp only [extract,h,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,← mul_sub,mul_assoc]

private def jointSquare (p : ℝ × ℝ) := square 1 p.1 * square 1 p.2

private lemma measurable_jointSquare : Measurable jointSquare := by
  unfold jointSquare square
  fun_prop

namespace Scaling
variable (h : Scaling μ H)
include h

omit [IsProbabilityMeasure μ] in
theorem pair_scale (ht : 0 < t) (x y : ℝ) (ha : 0 < a) :
    IdentDistrib (pair H t x y a)
      (pair H 1 ((x-y)*(width t)⁻¹) 0 (a*(width t)⁻¹)) μ μ := by
  have g := (h.scale t ht x y a ha).comp (u := extract a) (by unfold extract; fun_prop)
  have hg := width_pos ht
  rw [extract_pair] at g
  simp only [Function.comp_def,extract_scaled hg] at g
  rw [← extract_pair H 1]
  exact g

omit [IsProbabilityMeasure μ] in
lemma realize : Realizes (unitKernel μ H) μ (H 1) (H 0) Set.univ Set.univ := by
  intro x y δ hδ _ _ _ _
  have g := h.pair_scale (t:=1) one_pos x y hδ
  simp only [width,Real.one_rpow,inv_one,mul_one] at g
  have e := (g.comp measurable_jointSquare).integral_eq
  simpa only [Function.comp_apply,jointSquare,pair,unitKernel] using e

omit [IsProbabilityMeasure μ] in
lemma observe (ha : 0 < a) (hτ : 0 < τ) (w : ℝ)
    (ht : 0 < t) (x y : ℝ) :
    IdentDistrib (fun ω => (slope H a τ w t x ω,slope H a τ w 0 y ω))
      (pair H 1 ((x-y-w*t)*(width τ/a*width t)⁻¹) 0 ((width τ/a*width t)⁻¹)) μ μ := by
  have g := h.pair_scale (mul_pos hτ ht) (a*(x-w*t)) (a*y) ha
  have hw : width (τ*t) = width τ * width t := Real.mul_rpow hτ.le ht.le
  have he : (width τ/a*width t)⁻¹ = a*(width (τ*t))⁻¹ := by
    rw [hw,div_eq_mul_inv,mul_inv,mul_inv,mul_inv,inv_inv]
    ring
  rw [he,show (x-y-w*t)*(a*(width (τ*t))⁻¹) = (a*(x-w*t)-a*y)*(width (τ*t))⁻¹ by ring]
  simp only [slope,mul_zero,sub_zero]
  exact g

omit [IsProbabilityMeasure μ] in
theorem covariance (ha : 0 < a) (hτ : 0 < τ) (w : ℝ)
    (ht : 0 < t) (x y : ℝ) :
    quadratic μ (slope H a τ w) t x y =
      unitKernel μ H (width τ/a*width t)⁻¹ ((x-y-w*t)*(width τ/a*width t)⁻¹) := by
  have e := ((h.observe ha hτ w ht x y).comp measurable_jointSquare).integral_eq
  simpa only [Function.comp_apply,jointSquare,pair,unitKernel,quadratic] using e

end Scaling

end Height
end Kpz.ModeExclusion
