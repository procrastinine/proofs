module

public import Mbl.LateTime.Tails
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The Euclidean metric on the complex phases

A Lipschitz bound measured in the complex coordinates controls the
gradient in turns. Testing the directional derivative on the gradient
itself avoids a factor equal to the number of levels.
-/

@[expose] public section
noncomputable section

open UnitAddTorus Filter Finset
open scoped Topology

namespace Mbl.LateTime

open Nonresonance

lemma phaseValue_chord (x : UnitAddCircle) (r : ℝ) :
    ‖phaseValue (x + (r:UnitAddCircle)) - phaseValue x‖ ^ 2 ≤ (2 * Real.pi * r) ^ 2 := by
  rw [phaseValue_add, phaseValue_coe, ← mul_sub_one, norm_mul, norm_phaseValue, one_mul]
  have hh := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * r)
  simpa only [Real.norm_eq_abs, sq_abs] using
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hh

variable {ι κ : Type*}

variable [Fintype ι]

/-- Squared Euclidean distance of the tuples of complex numbers of modulus one. -/
def chordSq (x y : UnitAddTorus ι) : ℝ := ∑ i, ‖phaseValue (x i) - phaseValue (y i)‖ ^ 2

lemma chordSq_bound (x : UnitAddTorus ι) (t : ℝ) (z : ι → ℝ) :
    chordSq (x + turns t z) x ≤ (2 * Real.pi)^2 * t^2 * ∑ i, (z i)^2 := by
  unfold chordSq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact (phaseValue_chord (x i) (t * z i)).trans (by apply le_of_eq; ring)

variable {s : ι → κ} {E : ι → ℝ}
    {f : UnitAddTorus ι → ℝ} {g : UnitAddTorus ι → ι → ℝ} {K L m r : ℝ}

namespace PhaseGradient

theorem directional_bound (h : PhaseGradient f g) (hK : 0 ≤ K)
    (hl : ∀ x y, (f x - f y) ^ 2 ≤ K * chordSq x y)
    (x : UnitAddTorus ι) (z : ι → ℝ) :
    (∑ i, g x i * z i)^2 ≤ K * (2 * Real.pi)^2 * ∑ i, (z i)^2 := by
  refine le_of_tendsto ((h.along x z).tendsto_slope.pow 2) ?_
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  rw [slope_def_field, turns_zero, add_zero, sub_zero, div_pow,
    div_le_iff₀ (sq_pos_of_ne_zero ht')]
  apply (hl _ _).trans
  apply (mul_le_mul_of_nonneg_left (chordSq_bound x t z) hK).trans
  exact le_of_eq (by ring)

theorem chord_bound (h : PhaseGradient f g) (hK : 0 ≤ K)
    (hl : ∀ x y, (f x - f y) ^ 2 ≤ K * chordSq x y) (x : UnitAddTorus ι) :
    ∑ i, (g x i)^2 ≤ K * (2 * Real.pi)^2 := by
  have hh := h.directional_bound hK hl x (g x)
  simp only [← sq] at hh
  set a := ∑ i, (g x i)^2
  by_contra! hn
  have ha : 0 < a := lt_of_le_of_lt (by positivity) hn
  exact (not_lt.mpr hh) (by rw [sq a]; exact mul_lt_mul_of_pos_right hn ha)

theorem phase_concentration (h : PhaseGradient f g) (hL : 0 < L)
    (hl : ∀ x y, (f x - f y) ^ 2 ≤ L^2 * chordSq x y)
    (he : TraceRelations s E) {p : Equiv.Perm ι} (hp : ∀ i, s (p i) = s i)
    (hm : ∀ x, m ≤ cosetMean p f x) (hr : 0 < r) :
    upperDensity {t | f (phases E t) ≤ m-r} ≤ Real.exp (-(r^2 / (8*Real.pi^2*L^2))) := by
  rw [show 8*Real.pi^2*L^2 = 2*(L^2*(2*Real.pi)^2) by ring]
  exact h.coset_lower_tail (by positivity) (h.chord_bound (sq_nonneg _) hl) he hp hm hr

theorem phase_concentration_upper (h : PhaseGradient f g) (hL : 0 < L)
    (hl : ∀ x y, (f x - f y) ^ 2 ≤ L^2 * chordSq x y)
    (he : TraceRelations s E) {p : Equiv.Perm ι} (hp : ∀ i, s (p i) = s i)
    (hm : ∀ x, cosetMean p f x ≤ m) (hr : 0 < r) :
    upperDensity {t | m+r ≤ f (phases E t)} ≤ Real.exp (-(r^2 / (8*Real.pi^2*L^2))) := by
  rw [show 8*Real.pi^2*L^2 = 2*(L^2*(2*Real.pi)^2) by ring]
  exact h.coset_upper_tail (by positivity) (h.chord_bound (sq_nonneg _) hl) he hp hm hr

end PhaseGradient

end Mbl.LateTime
