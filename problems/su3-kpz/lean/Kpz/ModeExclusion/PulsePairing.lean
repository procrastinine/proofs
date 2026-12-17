import Kpz.ModeExclusion.PulseList

/-!
# Spin cut and scalar pulse under a product of rows

The scalar change is approximated by pairing the initial stationary plane
with the total spin cut. Its error over a concatenation of lists contains
one extra term, the pairing of the cut over the second list with the plane
increment over the first list. Commutation controls this increment by the
first spin cut. The pairing may take values in an arbitrary normed space,
in particular in the space of integrable random variables.
-/
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal

namespace Kpz.ModeExclusion.Poisson

open Kpz.Profile

variable {X H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The spin cut `C` is added by the cocycle rule. The stationary plane
`D` changes by `(T - 1) C / 2` for a commuting isometry `T`. The scalar
observable `Y` transforms by the action `V`, and `pair` is equivariant for
these two actions. Only the listed instances of equivariance are used. -/
structure Pairing (X H E : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  U : List X → H →ₗᵢ[ℝ] H
  V : List X → E →ₗᵢ[ℝ] E
  T : H →ₗᵢ[ℝ] H
  C : List X → H
  D : H
  Y : E
  pair : H →ₗ[ℝ] H →ₗ[ℝ] E
  contraction : ∀ v w, ‖pair v w‖ ≤ ‖v‖ * ‖w‖
  empty : C [] = 0
  start : V [] Y = Y
  add : ∀ l k, C (l ++ k) = C l + U l (C k)
  step : ∀ l k, V (l ++ k) Y = V l (V k Y)
  plane : ∀ l, U l D - D = (1/2:ℝ) • (T (C l) - C l)
  equivariant : ∀ l k, V l (pair D (C k)) = pair (U l D) (U l (C k))

namespace Pairing

variable (P : Pairing X H E)

/-- The leading term uses only the initial plane. -/
def error (l : List X) : E := P.V l P.Y - P.Y - P.pair P.D (P.C l)

/-- The squared norm of the spin cut. -/
def spin (l : List X) : ℝ := ‖P.C l‖^2

/-- A norm estimate on the scalar residual. -/
def remainder (l : List X) : ℝ := ‖P.error l‖

lemma plane_change (l : List X) : ‖P.U l P.D - P.D‖ ≤ ‖P.C l‖ := by
  rw [P.plane, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ))]
  have h := norm_sub_le (P.T (P.C l)) (P.C l)
  rw [P.T.norm_map] at h
  linarith

lemma error_append (l k : List X) :
    P.error (l ++ k) = P.error l + P.V l (P.error k) +
      P.pair (P.U l P.D - P.D) (P.U l (P.C k)) := by
  simp only [error, P.step, P.add, map_add, map_sub, P.equivariant, LinearMap.sub_apply]
  abel

lemma remainder_append (l k : List X) :
    P.remainder (l ++ k) ≤ P.remainder l + P.remainder k + ‖P.C l‖ * ‖P.C k‖ := by
  unfold remainder
  rw [P.error_append]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans_eq ?_)
    ((P.contraction _ _).trans ?_))
  · rw [LinearIsometry.norm_map]
  · rw [LinearIsometry.norm_map]
    exact mul_le_mul_of_nonneg_right (P.plane_change _) (norm_nonneg _)

private lemma weighted_pair {x y w : ℝ} (hw : 0 < w) :
    x*y ≤ (w*x^2 + w⁻¹*y^2)/2 := by
  rw [← div_eq_inv_mul]
  field_simp
  nlinarith [sq_nonneg (w*x-y)]

lemma spin_append (l k : List X) {w : ℝ} (hw : 0 < w) :
    P.spin (l ++ k) ≤ (1+w) * P.spin l + (1+w⁻¹) * P.spin k := by
  unfold spin
  rw [P.add]
  apply (pow_le_pow_left₀ (by positivity) (norm_add_le _ _) 2).trans
  rw [LinearIsometry.norm_map]
  linarith only [weighted_pair (x := ‖P.C l‖) (y := ‖P.C k‖) hw]

lemma change (l : List X) :
    ‖P.V l P.Y - P.Y‖ ≤ P.remainder l + (‖P.D‖^2 + P.spin l)/2 := by
  have h := (norm_sub_le (P.error l) (-P.pair P.D (P.C l)))
  rw [error, sub_neg_eq_add, sub_add_cancel, norm_neg] at h
  exact h.trans (add_le_add_right ((P.contraction _ _).trans
    (by simpa [spin] using weighted_pair (x := ‖P.D‖) (y := ‖P.C l‖) zero_lt_one)) _)

lemma spin_bound {c : ℝ} (hc : ∀ x, ‖P.C [x]‖ ≤ c) (l : List X) :
    ‖P.C l‖ ≤ (l.length:ℝ) * c := by
  induction l with
  | nil => simp [P.empty]
  | cons a l ih =>
    rw [show a::l = [a] ++ l by rfl, P.add]
    apply (norm_add_le _ _).trans
    rw [LinearIsometry.norm_map, List.length_append]
    simp only [List.length_cons, List.length_nil, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
    linarith only [hc a, ih]


variable [MeasurableSpace X]

/-- These are ordinary measurable functions of the row labels, at each
fixed length. The last bound concerns just one spin cut. -/
structure MeasurableCosts : Prop where
  spin : ∀ n, Measurable fun x => P.spin (rows n x)
  remainder : ∀ n, Measurable fun x => P.remainder (rows n x)
  bounded : ∃ c : ℝ, ∀ x, ‖P.C [x]‖ ≤ c

variable {P} {ν : Measure X} [IsProbabilityMeasure ν]

lemma MeasurableCosts.pulse (h : P.MeasurableCosts) (ν : Measure X)
    [IsProbabilityMeasure ν] : Pulse ν P.remainder P.spin := by
  obtain ⟨c,hc⟩ := h.bounded
  have hb (n : ℕ) (x : ℕ → X) : ‖P.C (rows n x)‖ ≤ n*c := by
    simpa [rows] using P.spin_bound hc (rows n x)
  refine ⟨⟨fun _ => norm_nonneg _, ?_, h.remainder, ?_⟩,
    ⟨fun _ => sq_nonneg _, ?_, h.spin, ?_⟩, fun l k w hw => P.spin_append l k hw, ?_⟩
  · simp [Pairing.remainder, error, P.start, P.empty]
  · intro n
    refine (integrable_const (‖P.Y‖+‖P.Y‖+‖P.D‖*(n*c))).mono'
      (h.remainder n).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Pairing.remainder, norm_norm, error]
    apply (norm_sub_le _ _).trans
    exact add_le_add ((norm_sub_le _ _).trans_eq (by rw [LinearIsometry.norm_map]))
      ((P.contraction _ _).trans (mul_le_mul_of_nonneg_left (hb n x) (norm_nonneg _)))
  · simp [Pairing.spin, P.empty]
  · intro n
    refine (integrable_const ((n*c)^2)).mono'
      (h.spin n).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Pairing.spin, Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb n x) 2
  · intro l k w hw
    exact (P.remainder_append l k).trans (add_le_add_right (weighted_pair hw) _)

lemma MeasurableCosts.scalar (h : P.MeasurableCosts) (ν : Measure X)
    [IsProbabilityMeasure ν] (r : ℝ≥0) :
    (∫ p, ‖P.V (rows p.1 p.2) P.Y - P.Y‖ ∂sampleLaw r ν) ≤
        cost ν P.remainder r + (‖P.D‖^2 + cost ν P.spin r)/2 := by
  have ha := h.pulse ν
  obtain ⟨hf,he⟩ := ha.remainder.sample_cost (ha.remainder_cost r).1
  obtain ⟨hb,hd⟩ := ha.spin.sample_cost (ha.spin_cost r).1
  have hu : Integrable (fun p => (‖P.D‖^2 + P.spin (rows p.1 p.2))/2) (sampleLaw r ν) :=
    ((integrable_const _).add hb).div_const 2
  apply (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    (hf.add hu) (.of_forall fun _ => P.change _)).trans_eq
  simp only [Pi.add_apply]
  rw [integral_add hf hu, integral_div, integral_add (integrable_const _) hb, integral_const,
    probReal_univ, one_smul, he, hd]

/-- The scalar motion is estimated using the one-row residual and
spin-cut second moments alone. All lists have the original Poisson law. -/
theorem MeasurableCosts.motion (h : P.MeasurableCosts)
    (r : ℝ≥0) (k : ℕ) {B : ℝ}
    (hb : ∀ j ≤ k, cost ν P.spin (r/2^j) ≤ B/2^j) :
    (∫ p, ‖P.V (rows p.1 p.2) P.Y - P.Y‖ ∂sampleLaw r ν) ≤
      (r:ℝ) * single ν P.remainder + (k+1)*(B/2) +
        (r:ℝ)^2 / 2^k * (single ν P.spin / 2) + ‖P.D‖^2/2 := by
  have h0 : cost ν P.spin r ≤ B := by simpa using hb 0 k.zero_le
  have h1 := (h.pulse ν).uniform r k (B := B)
    (fun j hj => hb _ (Nat.succ_le_iff.mpr (mem_range.mp hj)))
  apply (h.scalar ν r).trans
  linarith only [h0, h1]

end Pairing

end Kpz.ModeExclusion.Poisson
