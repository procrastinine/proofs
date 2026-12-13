module

public import Kpz.Profile.WavePainleveCancellation
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# An exact primitive for the stationary Airy integral

The three moments of the squared Airy function can be reduced to its
value and derivative at the lower endpoint. The polynomial from the
stationary curvature thus becomes a cubic form. Subtracting an explicit
total derivative leaves a single integral with a regular coefficient.
-/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace Kpz.Profile.Painleve

namespace Airy

/-- The differential equation is imposed on the full real axis. -/
structure Equation (A B : ℝ → ℝ) : Prop where
  first : ∀ v, HasDerivAt A (B v) v
  second : ∀ v, HasDerivAt B (v*A v) v

variable {A B : ℝ → ℝ}

lemma Equation.cont_first (h : Equation A B) : Continuous A :=
  continuous_iff_continuousAt.mpr fun v => (h.first v).continuousAt

lemma Equation.cont_second (h : Equation A B) : Continuous B :=
  continuous_iff_continuousAt.mpr fun v => (h.second v).continuousAt

def moment0 (A B : ℝ → ℝ) (v : ℝ) := B v ^ 2 - v*A v^2
def moment1 (A B : ℝ → ℝ) (v : ℝ) := (-2*v*moment0 A B v - A v * B v)/3
def moment2 (A B : ℝ → ℝ) (v : ℝ) :=
  (8*v^2*moment0 A B v + 4*v*A v*B v + 3*A v^2)/15

lemma Equation.moment0_deriv (h : Equation A B) (v : ℝ) :
    HasDerivAt (moment0 A B) (-(A v^2)) v := by
  refine (((h.second v).pow 2).sub ((hasDerivAt_id' v).mul ((h.first v).pow 2))).congr_deriv ?_
  simp
  ring

lemma Equation.moment1_deriv (h : Equation A B) (v : ℝ) :
    HasDerivAt (moment1 A B) (-moment0 A B v) v := by
  have ht := ((hasDerivAt_id' v).const_mul (-2:ℝ)).mul (h.moment0_deriv v)
  refine ((ht.sub ((h.first v).mul (h.second v))).div_const 3).congr_deriv ?_
  simp [moment0]
  ring

lemma Equation.moment2_deriv (h : Equation A B) (v : ℝ) :
    HasDerivAt (moment2 A B) (-2*moment1 A B v) v := by
  have ht := (((hasDerivAt_id' v).pow 2).const_mul 8).mul (h.moment0_deriv v)
  have hp := (((hasDerivAt_id' v).const_mul 4).mul (h.first v)).mul (h.second v)
  refine (((ht.add hp).add (((h.first v).pow 2).const_mul 3)).div_const 15).congr_deriv ?_
  simp [moment0,moment1]
  ring

def correction (y v w : ℝ) := 2*y - (v+3*y^2)*(w-v) + (w-v)^2

def tail (A B : ℝ → ℝ) (y v w : ℝ) :=
  correction y v w * moment0 A B w + (2*(w-v)-(v+3*y^2)) * moment1 A B w + moment2 A B w

lemma Equation.tail_deriv (h : Equation A B) (y v w : ℝ) :
    HasDerivAt (tail A B y v) (-(correction y v w * A w^2)) w := by
  have he := (hasDerivAt_id' w).sub_const v
  have hc := ((he.const_mul (v+3*y^2)).const_sub (2*y)).add (he.pow 2)
  have hm := ((he.const_mul 2).sub_const (v+3*y^2)).mul (h.moment1_deriv w)
  refine (((hc.mul (h.moment0_deriv w)).add hm).add (h.moment2_deriv w)).congr_deriv ?_
  simp [correction]
  ring

def tilt (y v : ℝ) := Real.exp (y*v-y^3/3)
def step (y : ℝ) := (y^3)⁻¹
def unitVariable (y v : ℝ) := v/y^2
def raw (A B : ℝ → ℝ) (y v : ℝ) := tilt y v * A v * (4*A v^2 + tail A B y v v)
def surface (A B : ℝ → ℝ) (y v : ℝ) :=
  y^5 * tilt y v * (primitive (step y) (unitVariable y v)).eval (A v) (B v/y)
def amplitude (A B : ℝ → ℝ) (P : ℝ → Form ℝ) (y v : ℝ) :=
  tilt y v * (P (unitVariable y v)).eval (A v) (B v/y)

lemma raw_eq {y : ℝ} (hy : y ≠ 0) (v : ℝ) :
    raw A B y v = y^6 * tilt y v *
      (stationary (step y) (unitVariable y v)).eval (A v) (B v/y) := by
  simp only [raw,tail,correction,moment0,moment1,moment2,Form.eval,stationary,step,unitVariable]
  field_simp
  ring

set_option maxHeartbeats 800000 in
lemma Equation.primitive_deriv (h : Equation A B) {y : ℝ} (hy : y ≠ 0)
    {P : ℝ → Form ℝ} {D : Form ℝ} {v : ℝ} (hd : FormDeriv P D (unitVariable y v)) :
    HasDerivAt (fun w => y^5 * tilt y w * (P (unitVariable y w)).eval (A w) (B w/y))
      (y^6 * tilt y v *
        ((action (unitVariable y v) (P (unitVariable y v))).eval (A v) (B v/y) +
          step y * D.eval (A v) (B v/y))) v := by
  have hx := h.first v
  have hz := (h.second v).div_const y
  have hr := (hasDerivAt_id' v).div_const (y^2)
  have ht : HasDerivAt (tilt y) (tilt y v * y) v := by
    unfold tilt
    simpa only [mul_one] using ((((hasDerivAt_id' v).const_mul y).sub_const (y^3/3)).exp)
  have h₀ := (hd.a.comp v hr).mul (hx.pow 3)
  have h₁ := ((hd.b.comp v hr).mul (hx.pow 2)).mul hz
  have h₂ := ((hd.c.comp v hr).mul hx).mul (hz.pow 2)
  have h₃ := (hd.d.comp v hr).mul (hz.pow 3)
  refine ((ht.const_mul (y^5)).mul (((h₀.add h₁).add h₂).add h₃)).congr_deriv ?_
  simp only [Form.eval,action,step,unitVariable,Pi.pow_apply,Pi.add_apply,Pi.mul_apply,
    Function.comp_apply]
  push_cast
  field_simp
  ring

theorem Equation.surface_deriv (h : Equation A B) {y v : ℝ} (hy : y ≠ 0)
    (hv : unitVariable y v ≠ 1) :
    HasDerivAt (surface A B y) (raw A B y v - step y * amplitude A B remainder y v) v := by
  refine (h.primitive_deriv hy (Airy.primitive_deriv (step y) hv)).congr_deriv ?_
  rw [raw_eq hy,cancel _ hv]
  unfold amplitude step
  field_simp
  ring

/-- The primitive has a pole at `r = 1`, outside the truncated interval. -/
structure Regular (P : ℝ → Form ℝ) : Prop where
  a : ∀ r, r ≠ 1 → ContinuousAt (fun u => (P u).a) r
  b : ∀ r, r ≠ 1 → ContinuousAt (fun u => (P u).b) r
  c : ∀ r, r ≠ 1 → ContinuousAt (fun u => (P u).c) r
  d : ∀ r, r ≠ 1 → ContinuousAt (fun u => (P u).d) r

theorem remainder_regular : Regular remainder := by
  have hs : ∀ (P : Fraction) (r : ℝ), r ≠ 1 → ContinuousAt (fun u => -P.slope u) r := by
    intro P r hr
    have he := sub_ne_zero.mpr hr
    unfold Fraction.slope
    fun_prop (disch := positivity)
  exact ⟨hs _,hs _,hs _,hs _⟩

def leading (_ : ℝ) : Form ℝ := ⟨1,0,0,0⟩

theorem leading_regular : Regular leading :=
  ⟨fun _ _ => continuousAt_const,fun _ _ => continuousAt_const,
    fun _ _ => continuousAt_const,fun _ _ => continuousAt_const⟩

theorem Regular.eval_limit {P : ℝ → Form ℝ} (hp : Regular P)
    {ι : Type*} {l : Filter ι} {f X Y : ι → ℝ} {r a b : ℝ}
    (hr : r ≠ 1) (hf : Tendsto f l (𝓝 r)) (hX : Tendsto X l (𝓝 a))
    (hY : Tendsto Y l (𝓝 b)) :
    Tendsto (fun i => (P (f i)).eval (X i) (Y i)) l (𝓝 ((P r).eval a b)) := by
  exact (((((hp.a r hr).tendsto.comp hf).mul (hX.pow 3)).add
    ((((hp.b r hr).tendsto.comp hf).mul (hX.pow 2)).mul hY)).add
    ((((hp.c r hr).tendsto.comp hf).mul hX).mul (hY.pow 2))).add
    (((hp.d r hr).tendsto.comp hf).mul (hY.pow 3))

lemma Equation.raw_continuous (h : Equation A B) (y : ℝ) : Continuous (raw A B y) := by
  have hA := h.cont_first
  have hB := h.cont_second
  unfold raw tilt tail correction moment2 moment1 moment0
  fun_prop

lemma Equation.amplitude_continuous (h : Equation A B) {P : ℝ → Form ℝ} (hp : Regular P)
    {y v : ℝ} (hv : unitVariable y v ≠ 1) : ContinuousAt (amplitude A B P y) v := by
  have h₁ : ContinuousAt (unitVariable y) v := by unfold unitVariable; fun_prop
  have h₂ : ContinuousAt (tilt y) v := by unfold tilt; fun_prop
  exact h₂.mul (hp.eval_limit hv h₁ ((h.first v).continuousAt.tendsto)
    ((h.second v).continuousAt.tendsto.div_const y))

lemma unitVariable_mem {y v : ℝ} (hy : 0 < y) (hv : v ∈ Icc 0 (y^2/2)) :
    unitVariable y v ∈ Icc 0 (1/2) := by
  refine ⟨div_nonneg hv.1 (sq_nonneg _),?_⟩
  rw [unitVariable, div_le_iff₀ (by positivity : (0 : ℝ) < y^2)]
  linarith [hv.2]

theorem Equation.stationary_reduction (h : Equation A B) {y : ℝ} (hy : 0 < y) :
    ∫ v in (0:ℝ)..y^2/2, raw A B y v =
      surface A B y (y^2/2) - surface A B y 0 +
        step y * ∫ v in (0:ℝ)..y^2/2, amplitude A B remainder y v := by
  have h₁ : IntervalIntegrable (raw A B y) volume 0 (y^2/2) :=
    (h.raw_continuous y).intervalIntegrable _ _
  have he : ∀ v ∈ uIcc 0 (y^2/2), unitVariable y v ≠ 1 := by
    rw [uIcc_of_le (by positivity : (0:ℝ) ≤ y^2/2)]
    exact fun v hv => ne_of_lt (lt_of_le_of_lt (unitVariable_mem hy hv).2 (by norm_num))
  have h₂ : IntervalIntegrable (fun v => step y * amplitude A B remainder y v)
      volume 0 (y^2/2) := ContinuousOn.intervalIntegrable fun v hv =>
    ((h.amplitude_continuous remainder_regular (he v hv)).const_mul _).continuousWithinAt
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v hv => h.surface_deriv hy.ne' (he v hv)) (h₁.sub h₂)
  rw [intervalIntegral.integral_sub h₁ h₂,intervalIntegral.integral_const_mul] at hd
  exact sub_eq_iff_eq_add.mp hd

end Airy

end Kpz.Profile.Painleve
