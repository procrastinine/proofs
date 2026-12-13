module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# A single isotropic rank-one step

Suppose the squared stretch of a linear map equals a scalar
times the identity plus a rank-one update. On two nested planes
differing by one dimension, the determinant ratio depends only on
the projected mass and the extra coordinate. Two mixed moments
of these variables suffice to estimate its expectation.

The strict sign of the second derivative at zero gives the
estimate for a whole neighbourhood, including zero and negative
steps. The size of the neighbourhood may depend on the dimension.
-/

@[expose] public section

noncomputable section

open Real Filter Set MeasureTheory
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {n r x s : ℝ}

def tilt (x : ℝ) := exp (2*x) - 1

private lemma tilt_deriv (x : ℝ) : HasDerivAt tilt (2 * exp (2*x)) x := by
  simpa only [tilt,mul_one,mul_comm (exp _)] using!
    (((hasDerivAt_id' x).const_mul 2).exp.sub_const 1)

private def gap (n b c k x : ℝ) :=
  exp ((2/n)*x+b*x^2) - (1 + tilt x / n - c * tilt x ^ 2 + k * tilt x ^ 3)

private def slope (n b c k x : ℝ) :=
  exp ((2/n)*x+b*x^2) * (2/n + b*(2*x)) -
    (2 * exp (2*x)/n - c*(2*tilt x*(2*exp (2*x))) +
      k*(3*tilt x^2*(2*exp (2*x))))

private lemma gap_deriv (n b c k : ℝ) : deriv (gap n b c k) = slope n b c k := by
  funext x
  have hx := hasDerivAt_id' x
  have hg := (((hx.const_mul (2/n)).add ((hx.pow 2).const_mul b)).exp).sub
    (((((tilt_deriv x).div_const n).const_add 1).sub
      (((tilt_deriv x).pow 2).const_mul c)).add (((tilt_deriv x).pow 3).const_mul k))
  simpa only [gap,slope,Pi.pow_apply,Nat.cast_ofNat,mul_one,Nat.reduceSub,pow_one] using! hg.deriv

private lemma slope_deriv (n b c k : ℝ) :
    deriv (slope n b c k) 0 = (2/n)^2+2*b-(4/n-8*c) := by
  have hx := hasDerivAt_id' (0:ℝ)
  have hy := ((hx.const_mul 2).exp.const_mul 2)
  have hz := tilt_deriv 0
  have hd := (((hx.const_mul (2/n)).add ((hx.pow 2).const_mul b)).exp.mul
    (((hx.const_mul 2).const_mul b).const_add (2/n))).sub
      (((hy.div_const n).sub (((hz.const_mul 2).mul hy).const_mul c)).add
        (((((hz.pow 2).const_mul 3).mul hy)).const_mul k))
  convert hd.deriv using 1
  · rfl
  simp [tilt]
  ring

private lemma eventual_gap (hn : 0 < n) (r k : ℝ) :
    ∀ᶠ x in 𝓝 (0:ℝ), 1 + tilt x/n - r/(n*(n+1))*tilt x^2 + k * tilt x^3 ≤
      exp ((2/n)*x + (2*(n-2*r)/(n*(n+1)))*x^2) := by
  let b := 2*(n-2*r)/(n*(n+1))
  let c := r/(n*(n+1))
  let f := gap n b c k
  have hd : deriv (deriv f) 0 > 0 := by
    rw [show f = gap n b c k from rfl,gap_deriv,slope_deriv]
    have he : (2/n)^2+2*b-(4/n-8*c) = 4/(n^2*(n+1)) := by
      unfold b c
      field_simp
      ring
    rw [he]
    positivity
  have h₀ : deriv f 0 = 0 := by
    rw [show f = gap n b c k from rfl,gap_deriv]
    simp [slope,tilt]
  have h₁ : ContinuousAt f 0 := by unfold f gap tilt; fun_prop
  have h₂ : ∀ᶠ x in 𝓝 (0:ℝ), f 0 ≤ f x := isLocalMin_of_deriv_deriv_pos hd h₀ h₁
  filter_upwards [h₂] with x hx
  have he : f 0 = 0 := by simp [f,gap,tilt]
  rw [he] at hx
  exact sub_nonneg.mp hx

def Fine (n r x : ℝ) : Prop :=
  |tilt x| ≤ 1/2 ∧
    1 + tilt x/n - r/(n*(n+1))*tilt x^2 + 2 * |tilt x^3| ≤
      exp ((2/n)*x + (2*(n-2*r)/(n*(n+1)))*x^2)

theorem fine (hn : 0 < n) (r : ℝ) : ∀ᶠ x in 𝓝 (0:ℝ), Fine n r x := by
  have he : ∀ᶠ x in 𝓝 (0:ℝ), |tilt x| < 1/2 :=
    (tilt_deriv 0).continuousAt.abs.eventually
      (gt_mem_nhds (by norm_num [tilt]))
  filter_upwards [he,eventual_gap hn r 2,eventual_gap hn r (-2)] with x hx hp hm
  refine ⟨hx.le,?_⟩
  rcases abs_cases (tilt x ^ 3) with ⟨h,_⟩|⟨h,_⟩
  · rwa [h]
  rw [h,mul_neg,← neg_mul]
  exact hm

def ratio (s X Y : ℝ) := (1 + s * (X + Y))/(1 + s*Y)

variable {X Y : ℝ}

private lemma denominator (hs : |s| ≤ 1/2) (hy : Y ∈ Icc (0:ℝ) 1) :
    1/2 ≤ 1 + s*Y := by
  linarith only [mul_le_mul_of_nonneg_right (abs_le.mp hs).1 hy.1,hy.2]

lemma ratio_pos (hs : |s| ≤ 1/2) (hx : X ∈ Icc (0:ℝ) 1) (hy : Y ∈ Icc (0:ℝ) 1) :
    0 ≤ ratio s X Y := by
  refine div_nonneg ?_ ((by norm_num : (0:ℝ) ≤ 1/2).trans (denominator hs hy))
  linarith only [mul_le_mul_of_nonneg_right (abs_le.mp hs).1 (add_nonneg hx.1 hy.1),hx.2,hy.2]

lemma ratio_le (hs : |s| ≤ 1/2) (hx : X ∈ Icc (0:ℝ) 1) (hy : Y ∈ Icc (0:ℝ) 1) :
    ratio s X Y ≤ 1 + s*X - s^2*(X*Y) + 2*|s^3| := by
  have h := denominator hs hy
  have h₁ : X * Y^2 ≤ 1 := (mul_le_of_le_one_left (sq_nonneg Y) hx.2).trans
    (pow_le_one₀ hy.1 hy.2)
  have h₂ : s^3 * (X*Y^2) ≤ 2*|s^3| * (1 + s*Y) := by
    have h₃ := mul_le_mul (le_abs_self (s^3)) h₁ (mul_nonneg hx.1 (sq_nonneg _)) (abs_nonneg _)
    linarith only [h₃,mul_le_mul_of_nonneg_left h (abs_nonneg (s^3))]
  rw [ratio,div_le_iff₀ (by linarith only [h])]
  linarith only [h₂]

section Probability

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} {A U V : Ξ → ℝ}

/-- Only two moments of the incoming unit vector are used. The weight
is the squared length accumulated before applying this factor. -/
structure Coordinates (ν : Measure Ξ) (A U V : Ξ → ℝ) (n r : ℝ) : Prop where
  extra : Measurable U
  past : Measurable V
  extra_bound : ∀ᵐ ξ ∂ν, U ξ ∈ Icc (0:ℝ) 1
  past_bound : ∀ᵐ ξ ∂ν, V ξ ∈ Icc (0:ℝ) 1
  single : (∫ ξ, A ξ * U ξ ∂ν) = (∫ ξ, A ξ ∂ν)/n
  mixed : (∫ ξ, A ξ * U ξ * V ξ ∂ν) = r/(n*(n+1)) * ∫ ξ, A ξ ∂ν

lemma bounded_mul (ha : Integrable A ν) (hu : Measurable U)
    (hb : ∀ᵐ ξ ∂ν, U ξ ∈ Icc (0:ℝ) 1) : Integrable (fun ξ => A ξ * U ξ) ν := by
  refine ha.norm.mono' (ha.aestronglyMeasurable.mul hu.aestronglyMeasurable) ?_
  filter_upwards [hb] with ξ hξ
  rw [norm_mul,Real.norm_of_nonneg hξ.1]
  exact mul_le_of_le_one_right (norm_nonneg _) hξ.2

theorem Coordinates.step (h : Coordinates ν A U V n r) (ha : Integrable A ν)
    (hp : ∀ᵐ ξ ∂ν, 0 ≤ A ξ) (hx : Fine n r x) :
    Integrable (fun ξ => A ξ * ratio (tilt x) (U ξ) (V ξ)) ν ∧
      (∫ ξ, A ξ * ratio (tilt x) (U ξ) (V ξ) ∂ν) ≤
        exp ((2/n)*x + (2*(n-2*r)/(n*(n+1)))*x^2) * ∫ ξ, A ξ ∂ν := by
  let s := tilt x
  let G := fun ξ => A ξ + s*(A ξ*U ξ) - s^2*(A ξ*U ξ*V ξ) + 2*|s^3| * A ξ
  have hu := bounded_mul ha h.extra h.extra_bound
  have hv := bounded_mul hu h.past h.past_bound
  have h₁ : Integrable (fun ξ => A ξ + s*(A ξ*U ξ)) ν := ha.add (hu.const_mul _)
  have h₂ : Integrable (fun ξ => A ξ + s*(A ξ*U ξ) - s^2*(A ξ*U ξ*V ξ)) ν :=
    h₁.sub (hv.const_mul _)
  have hg : Integrable G ν := h₂.add (ha.const_mul _)
  have hc : ∀ᵐ ξ ∂ν, A ξ * ratio s (U ξ) (V ξ) ∈ Icc (0:ℝ) (G ξ) := by
    filter_upwards [hp,h.extra_bound,h.past_bound] with ξ hξ hu hv
    refine ⟨mul_nonneg hξ (ratio_pos hx.1 hu hv),?_⟩
    refine (mul_le_mul_of_nonneg_left (ratio_le hx.1 hu hv) hξ).trans_eq ?_
    unfold G s
    ring
  have hm : Measurable (fun ξ => ratio s (U ξ) (V ξ)) := by
    unfold ratio
    have := h.extra
    have := h.past
    fun_prop
  have hi : Integrable (fun ξ => A ξ * ratio s (U ξ) (V ξ)) ν :=
    hg.mono' (ha.aestronglyMeasurable.mul hm.aestronglyMeasurable)
      (hc.mono fun _ hh => by rw [Real.norm_of_nonneg hh.1]; exact hh.2)
  refine ⟨hi, (integral_mono_ae hi hg (hc.mono fun _ hh => hh.2)).trans ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hx.2 (integral_nonneg_of_ae hp))
  unfold G
  rw [integral_add h₂ (ha.const_mul _),integral_sub h₁ (hv.const_mul _),
    integral_add ha (hu.const_mul _),integral_const_mul,integral_const_mul,integral_const_mul,
    h.single,h.mixed]
  unfold s
  exact le_of_eq (by ring)

def clock (n x : ℝ) := x^2/(n*(n+1))

def applyStep (n a x : ℝ) (A U V : Ξ → ℝ) (ξ : Ξ) :=
  exp (-(2/n)*x - 2*a*clock n x) * (A ξ * ratio (tilt x) (U ξ) (V ξ))

/-- Successive quotient lengths with the deterministic drift a
removed. The directions can depend on all previous steps. -/
inductive Path (ν : Measure Ξ) (n r a : ℝ) : (Ξ → ℝ) → ℝ → Prop
  | start : Path ν n r a (fun _ => 1) 0
  | next {A U V : Ξ → ℝ} {t x : ℝ} (previous : Path ν n r a A t)
      (incoming : Coordinates ν A U V n r) (small : Fine n r x) :
      Path ν n r a (applyStep n a x A U V) (t + clock n x)
  | equal {A B : Ξ → ℝ} {t : ℝ} (previous : Path ν n r a A t) (h : A =ᵐ[ν] B) :
      Path ν n r a B t

variable [IsProbabilityMeasure ν] {a t : ℝ}

theorem Path.estimate (h : Path ν n r a A t) :
    (∀ᵐ ξ ∂ν, 0 ≤ A ξ) ∧ Integrable A ν ∧
      (∫ ξ, A ξ ∂ν) ≤ exp (2*(n-2*r-a)*t) := by
  induction h with
  | start => exact ⟨.of_forall fun _ => zero_le_one, integrable_const _, by simp⟩
  | equal _ hh ih =>
    obtain ⟨hp,hi,he⟩ := ih
    exact ⟨(hp.and hh).mono (fun _ he => he.1.trans he.2.le),hi.congr hh,(integral_congr_ae hh.symm).le.trans he⟩
  | @next A U V t x _ hin hx ih =>
    obtain ⟨hp,hi,he⟩ := ih
    obtain ⟨hi',he'⟩ := hin.step hi hp hx
    refine ⟨?_,hi'.const_mul _,?_⟩
    · filter_upwards [hp,hin.extra_bound,hin.past_bound] with ξ hp hu hv
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hp (ratio_pos hx.1 hu hv))
    unfold applyStep
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left
      (he'.trans (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le))
      (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add,← Real.exp_add]
    unfold clock
    congr 1
    ring

end Probability

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
