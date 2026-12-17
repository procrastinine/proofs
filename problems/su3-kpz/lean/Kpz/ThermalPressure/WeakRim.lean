import Kpz.ThermalPressure.GreenRelation

/-!
# Differentiating a distributional identity on the edge of the strip
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}

open scoped ContDiff

variable {f g u v : ℂ → ℂ} {D E : (ℝ → ℂ) → ℂ} {φ : ℝ → ℂ}


def stripSum (f : ℂ → ℂ) (y : ℝ) (z : ℂ) :=
  f (z + Complex.I * y) + f (z - Complex.I * y)

def axisPairing (φ : ℝ → ℂ) (f : ℂ → ℂ) := ∫ u : ℝ, φ u * f u

/-- In the sum of the boundary values of `f`, the regular part is
represented by `g` and the contact term acts by `D`. -/
structure WeakRim (f g : ℂ → ℂ) (D : (ℝ → ℂ) → ℂ) : Prop where
  strip : ∀ z : ℂ, |z.im| < 1/2 → AnalyticAt ℂ f z
  axis : ∀ u : ℝ, AnalyticAt ℂ g u
  tendsto : ∀ φ : ℝ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    Tendsto (fun y : ℝ => axisPairing φ (stripSum f y)) (𝓝[<] (1/2:ℝ))
      (𝓝 (axisPairing φ g + D φ))

lemma axis_continuous (h : ∀ u : ℝ, AnalyticAt ℂ f u) :
    Continuous (fun u : ℝ => f u) :=
  continuous_iff_continuousAt.mpr fun x => (h x).continuousAt.comp (f:=Complex.ofReal)
    Complex.continuous_ofReal.continuousAt

lemma axis_integrable (h : ∀ u : ℝ, AnalyticAt ℂ f u)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun u : ℝ => φ u * f u) :=
  (hφ.mul (axis_continuous h)).integrable_of_hasCompactSupport
    (hc.mul_right (f':=fun u : ℝ => f u))

lemma axisPairing_deriv (h : ∀ u : ℝ, AnalyticAt ℂ f u)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    axisPairing φ (deriv f) = -axisPairing (deriv φ) f := by
  obtain ⟨hd,he⟩ := contDiff_infty_iff_deriv.mp hφ
  exact integral_mul_deriv_eq_deriv_mul_of_integrable
    (u:=φ) (u':=deriv φ) (v:=fun x : ℝ => f x) (v':=fun x : ℝ => deriv f x)
    (fun x _ => (hd x).hasDerivAt)
    (fun x _ => (h x).differentiableAt.hasDerivAt.comp_ofReal)
    (axis_integrable (fun u => (h u).deriv) hφ.continuous hc)
    (axis_integrable h he.continuous hc.deriv)
    (axis_integrable h hφ.continuous hc)

namespace WeakRim

lemma shifts (h : WeakRim f g D) {y : ℝ} (hy : |y| < 1/2) (x : ℝ) :
    AnalyticAt ℂ (stripSum f y) x ∧
    HasDerivAt (stripSum f y) (stripSum (deriv f) y x) x := by
  have hp := h.strip (x + Complex.I*y) (by simpa using hy)
  have hm := h.strip (x - Complex.I*y) (by simpa using hy)
  have ha := (hasDerivAt_id' (x:ℂ)).add_const (Complex.I*y)
  have hb := (hasDerivAt_id' (x:ℂ)).sub_const (Complex.I*y)
  constructor
  · exact (hp.comp (f:=fun z => z + Complex.I*y) (analyticAt_id.add analyticAt_const)).add
      (hm.comp (f:=fun z => z - Complex.I*y) (analyticAt_id.sub analyticAt_const))
  · have hp' := hp.differentiableAt.hasDerivAt.comp (h₂:=f) (h:=fun z => z + Complex.I*y) _ ha
    have hm' := hm.differentiableAt.hasDerivAt.comp (h₂:=f) (h:=fun z => z - Complex.I*y) _ hb
    simp only [mul_one] at hp' hm'
    exact hp'.add hm'

lemma differentiated (h : WeakRim f g D) :
    WeakRim (deriv f) (deriv g) (fun φ => -D (deriv φ)) := by
  refine ⟨fun z hz => (h.strip z hz).deriv,fun x => (h.axis x).deriv,fun φ hφ hc => ?_⟩
  rw [axisPairing_deriv h.axis hφ hc, ← neg_add]
  refine (h.tendsto (deriv φ) (contDiff_infty_iff_deriv.mp hφ).2 hc.deriv).neg.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with y hy hy'
  have hu : |y| < 1/2 := by rw [abs_of_pos hy'];exact hy
  rw [←axisPairing_deriv (fun x => (h.shifts hu x).1) hφ hc]
  exact integral_congr_ae (Eventually.of_forall fun x => congrArg (φ x * ·) (h.shifts hu x).2.deriv)


lemma add (h : WeakRim f g D) (h' : WeakRim u v E) :
    WeakRim (f+u) (g+v) (D+E) := by
  refine ⟨fun z hz => (h.strip z hz).add (h'.strip z hz),
    fun x => (h.axis x).add (h'.axis x),fun φ hφ hc => ?_⟩
  have plus : ∀ {f g : ℂ → ℂ}, (∀ u : ℝ, AnalyticAt ℂ f u) →
      (∀ u : ℝ, AnalyticAt ℂ g u) → axisPairing φ (f+g) = axisPairing φ f + axisPairing φ g :=
    fun {f g} hf hg => by
      simp only [axisPairing,Pi.add_apply,mul_add]
      exact integral_add (axis_integrable hf hφ.continuous hc) (axis_integrable hg hφ.continuous hc)
  rw [plus h.axis h'.axis,Pi.add_apply,add_add_add_comm]
  refine ((h.tendsto φ hφ hc).add (h'.tendsto φ hφ hc)).congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with y hy hy'
  have hu : |y| < 1/2 := by rw [abs_of_pos hy'];exact hy
  rw [←plus (fun x => (h.shifts hu x).1) (fun x => (h'.shifts hu x).1)]
  congr 1
  ext z : 1
  simp only [stripSum,Pi.add_apply]
  abel

lemma smul (h : WeakRim f g D) (c : ℂ) :
    WeakRim (c • f) (c • g) (c • D) := by
  refine ⟨fun z hz => analyticAt_const.mul (h.strip z hz),
    fun x => analyticAt_const.mul (h.axis x),fun φ hφ hc => ?_⟩
  have mul (f : ℂ → ℂ) : axisPairing φ (c • f) = c * axisPairing φ f := by
    simp only [axisPairing,Pi.smul_apply,smul_eq_mul,mul_left_comm (φ _) c,integral_const_mul]
  rw [mul,Pi.smul_apply,smul_eq_mul,←mul_add]
  refine ((h.tendsto φ hφ hc).const_mul c).congr' <| Eventually.of_forall fun y => ?_
  dsimp only
  rw [←mul,show stripSum (c • f) y = c • stripSum f y by funext z;simp [stripSum,mul_add]]

lemma zero : WeakRim 0 0 0 :=
  ⟨fun _ _ => analyticAt_const,fun _ => analyticAt_const,fun φ _ _ => by
    simp [axisPairing,stripSum]⟩

lemma sum {ι : Type} (s : Finset ι) (f g : ι → ℂ → ℂ) (D : ι → (ℝ → ℂ) → ℂ)
    (h : ∀ a ∈ s, WeakRim (f a) (g a) (D a)) :
    WeakRim (∑ a ∈ s, f a) (∑ a ∈ s, g a) (∑ a ∈ s, D a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

lemma higher (h : WeakRim f g D) (n : ℕ) :
    WeakRim (iteratedDeriv n f) (iteratedDeriv n g)
      (fun φ => (-1:ℂ)^n * D (iteratedDeriv n φ)) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have he : (fun φ => (-1:ℂ)^(n+1) * D (iteratedDeriv (n+1) φ)) =
        fun φ => -((-1:ℂ)^n * D (iteratedDeriv n (deriv φ))) := by
      funext φ
      rw [iteratedDeriv_succ',pow_succ]
      ring
    rw [he,iteratedDeriv_succ,iteratedDeriv_succ]
    exact ih.differentiated

end WeakRim

end Kpz.ThermalPressure
