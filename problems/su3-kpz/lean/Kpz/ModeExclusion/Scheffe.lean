import Kpz.ModeExclusion.FejerDensity

/-!
# Convergence of probability densities against bounded tests

Subtracting the absolute difference from the sum gives a nonnegative
function dominated by twice the limiting density. This is the usual
proof of Scheffé's lemma.
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology Kpz.Transport
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate.Clock
open scoped ENNReal

namespace Kpz.Profile.Gauge.Rectangular

variable {P R L h x y : ℝ} {j : ℕ}


variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {f : ℕ → α → ℝ} {u g : α → ℝ}

lemma scheffe (hn : ∀ j x, 0 ≤ f j x) (hu : ∀ x, 0 ≤ u x)
    (hi : ∀ᶠ j in atTop, Integrable (f j) μ ∧ (∫ x, f j x ∂μ) = 1)
    (hv : Integrable u μ) (hw : (∫ x, u x ∂μ) = 1)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 (u x))) :
    Tendsto (fun j => ∫ x, |f j x-u x| ∂μ) atTop (𝓝 0) := by
  let v (j : ℕ) (x : α) := f j x + u x - |f j x - u x|
  have hm : ∀ᶠ j in atTop, Integrable (v j) μ :=
    hi.mono fun j hj => (hj.1.add hv).sub (hj.1.sub hv).abs
  have hlim : Tendsto (fun j => ∫ x, v j x ∂μ) atTop (𝓝 (∫ x, 2*u x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => 2*u x)
      (hm.mono fun _ hj => hj.aestronglyMeasurable) ?_ (hv.const_mul 2) ?_
    · filter_upwards with j
      exact .of_forall fun x => by
        rw [Real.norm_eq_abs,abs_le]
        unfold v
        have ha : |f j x-u x| ≤ f j x+u x := by
          rw [abs_le]; constructor <;> linarith [hu x,hn j x]
        constructor <;> linarith [le_abs_self (f j x-u x),hu x]
    · filter_upwards [hl] with x hx
      simpa only [sub_self,abs_zero,sub_zero,two_mul] using
        ((hx.add_const (u x)).sub (hx.sub_const (u x)).abs)
  rw [integral_const_mul,hw,mul_one] at hlim
  have he := hlim.const_sub 2
  rw [sub_self] at he
  refine he.congr' ?_
  filter_upwards [hi] with j hj
  unfold v
  have ha : Integrable (fun x => f j x+u x) μ := hj.1.add hv
  have hb : Integrable (fun x => |f j x-u x|) μ := (hj.1.sub hv).abs
  rw [integral_sub ha hb,integral_add hj.1 hv,hj.2,hw]
  ring

lemma bounded_test (hn : ∀ j x, 0 ≤ f j x) (hu : ∀ x, 0 ≤ u x)
    (hi : ∀ᶠ j in atTop, Integrable (f j) μ ∧ (∫ x, f j x ∂μ) = 1)
    (hv : Integrable u μ) (hw : (∫ x, u x ∂μ) = 1)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 (u x)))
    (hm : Measurable g) (hb : ∀ x, |g x| ≤ 1) :
    Tendsto (fun j => ∫ x, f j x*g x ∂μ) atTop (𝓝 (∫ x, u x*g x ∂μ)) := by
  have h := scheffe hn hu hi hv hw hl
  have hg {r : α → ℝ} (hr : Integrable r μ) := hr.mul_bdd hm.aestronglyMeasurable (c:=1)
    (.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb x)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [hi] with j hj
  rw [← integral_sub (hg hj.1) (hg hv)]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    ((hg hj.1).sub (hg hv)).norm (hj.1.sub hv).abs ?_)
  intro x
  simp only [Real.norm_eq_abs,← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hb x)

end Kpz.Profile.Gauge.Rectangular
