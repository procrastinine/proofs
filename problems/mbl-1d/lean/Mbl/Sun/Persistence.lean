module

public import Mbl.Sun.Positive

/-!
# Almost sure positivity even for a spin near the bath

The first spin can couple strongly. Subsequent spin interactions decay
in mean square. All field laws with bounded densities and uniformly
bounded support qualify. The more general condition allows unbounded
fields using only a summable sequence of tail probabilities.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun.Sequence.Chain

open Matrix MeasureTheory Mbl.Memory Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

variable {ν : ℕ → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)] {a : ℕ → ℝ}
  {b : ℕ} {α G ρ : ℝ}

theorem eventually_bounded (ha : (∑' k, ν (k+1) {x | a k < |x|}) ≠ ∞) :
    ∀ᵐ ω ∂Measure.infinitePi ν, ∀ᶠ k in atTop, |ω (k+1)| ≤ a k := by
  let E (k : ℕ) := {ω : ℕ → ℝ | a k < |ω (k+1)|}
  have h (k : ℕ) : (Measure.infinitePi ν) (E k) = ν (k+1) {x | a k < |x|} := by
    rw [← Measure.infinitePi_map_eval ν (k+1),
      Measure.map_apply (measurable_pi_apply (X := fun _ : ℕ => ℝ) (k+1)) (measurableSet_lt
        (measurable_const (a := a k))
        (show Measurable (fun x : ℝ => |x|) by fun_prop))]
    rfl
  have he : (∑' k, (Measure.infinitePi ν) (E k)) ≠ ∞ := by simp only [h]; exact ha
  filter_upwards [ae_eventually_notMem he] with ω hω
  exact hω.mono fun _ h' => le_of_not_gt h'

theorem nonzero_ae (h : BoundedDensity (ν 0) ρ) :
    ∀ᵐ ω ∂Measure.infinitePi ν, ω 0 ≠ 0 := by
  refine ae_of_ae_map (f := fun ω : ℕ → ℝ => ω 0) (p := fun x : ℝ => x ≠ 0)
    (μ := Measure.infinitePi ν) (measurable_pi_apply 0).aemeasurable ?_
  rw [Measure.infinitePi_map_eval, ae_iff]
  simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]
  exact le_zero_iff.mp ((h.2 {0}).trans (by simp))

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (C : Chain ι)

theorem weighted_summable (hN : (Fintype.card ι : ℝ) ≤ 2^b)
    (hν : ∀ j, BoundedDensity (ν j) ρ)
    (hG : 0 ≤ G) (hα : 0 < α) (hcrit : α < 1 / Real.sqrt 2)
    (hb : C.Moments ν (fun j => G * (α^(b+(j+1)))^2))
    (ha : ∀ k, 0 ≤ a k)
    (hs : Summable (fun k => a k * Real.sqrt (Real.sqrt 2 * α)^k)) :
    ∀ᵐ ω ∂Measure.infinitePi ν, Summable (fun k => a k * Real.sqrt (C.tailLoss k ω)) := by
  let q := Real.sqrt 2 * α
  let d := 8 * ρ * (Real.pi * G + 1) * q^(b+2) / (1 - Real.sqrt q)^2
  let X (k : ℕ) (ω : ℕ → ℝ) := (a k)^2 * C.tailLoss k ω
  have hn (k : ℕ) (ω : ℕ → ℝ) : 0 ≤ X k ω :=
    mul_nonneg (sq_nonneg _) (C.tailLoss_mem k ω).1
  have hi (k : ℕ) : Integrable (X k) (Measure.infinitePi ν) :=
    (C.tailLoss_integrable _ k).const_mul _
  have hρ := (hν 0).1
  have hq : 0 < q := by unfold q; positivity
  have hd : 0 ≤ d := by unfold d; positivity
  have hm (k : ℕ) : (∫ ω, X k ω ∂Measure.infinitePi ν) ≤ (a k)^2 * (d * q^k) := by
    unfold X
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ((C.tailLoss_mean hN hν hG hα hcrit hb k).trans_eq ?_)
      (sq_nonneg _)
    rw [show b+(k+1)+1 = b+2+k by omega, pow_add _ (b+2)]
    unfold d q
    ring
  have ht : Summable (fun k => Real.sqrt ((a k)^2 * (d*q^k))) := by
    refine (hs.mul_left (Real.sqrt d)).congr fun k => ?_
    have hp : (Real.sqrt q ^ k)^2 = q^k := by
      rw [← pow_mul, mul_comm k, pow_mul, Real.sq_sqrt hq.le]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (ha _), Real.sqrt_mul hd,
      ← hp, Real.sqrt_sq (by positivity)]
    unfold q
    ring
  filter_upwards [summable_sqrt_ae hn hi hm ht] with ω hω
  exact hω.congr fun k => by unfold X; rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (ha k)]

/-- A common, sample-dependent lower bound for the finite- and
infinite-volume infinite-time averages. -/
theorem persistence (hN : (Fintype.card ι : ℝ) ≤ 2^b)
    (hν : ∀ j, BoundedDensity (ν j) ρ)
    (hG : 0 ≤ G) (hα : 0 < α) (hcrit : α < 1 / Real.sqrt 2)
    (hb : C.Moments ν (fun j => G * (α^(b+(j+1)))^2))
    (ha : ∀ k, 0 ≤ a k)
    (hs : Summable (fun k => a k * Real.sqrt (Real.sqrt 2 * α)^k))
    (ht : (∑' k, ν (k+1) {x | a k < |x|}) ≠ ∞) :
    ∀ᵐ ω ∂Measure.infinitePi ν,
      ∃ d : ℝ, 0 < d ∧ (∀ n, d ≤ C.memory n ω) ∧
        d ≤ Average.weight (C.limit ω) ∧
        Tendsto (Average.mean (C.limit ω)) atTop (𝓝 (Average.weight (C.limit ω))) := by
  filter_upwards [nonzero_ae (hν 0), C.summable_ae hb (geometric_summable hG hα hcrit),
    C.weighted_summable hN hν hG hα hcrit hb ha hs, eventually_bounded ht]
    with ω h0 hi he hu
  refine C.positive_memory h0 hi (he.of_norm_bounded_eventually ?_)
  rw [Nat.cofinite_eq_atTop]
  exact hu.mono fun k hk => (Real.norm_of_nonneg (C.fieldError_nonneg k ω)).trans_le
    (mul_le_mul_of_nonneg_right hk (Real.sqrt_nonneg _))

/-- Bounded longitudinal fields, including independent uniforms on
the usual Quantum Sun interval. -/
theorem bounded_persistence (hN : (Fintype.card ι : ℝ) ≤ 2^b)
    (hν : ∀ j, BoundedDensity (ν j) ρ)
    (hG : 0 ≤ G) (hα : 0 < α) (hcrit : α < 1 / Real.sqrt 2)
    (hb : C.Moments ν (fun j => G * (α^(b+(j+1)))^2))
    {R : ℝ} (hR : 0 ≤ R) (hfield : ∀ k : ℕ, ν (k+1) {x | R < |x|} = 0) :
    ∀ᵐ ω ∂Measure.infinitePi ν,
      ∃ d : ℝ, 0 < d ∧ (∀ n, d ≤ C.memory n ω) ∧
        d ≤ Average.weight (C.limit ω) ∧
        Tendsto (Average.mean (C.limit ω)) atTop (𝓝 (Average.weight (C.limit ω))) := by
  apply C.persistence hN hν hG hα hcrit hb (fun _ => hR)
  · rw [lt_div_iff₀ (by positivity), mul_comm] at hcrit
    have hs : Real.sqrt (Real.sqrt 2 * α) < 1 := by
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ Real.sqrt 2 * α)]
    exact (summable_geometric_of_lt_one (Real.sqrt_nonneg _) hs).mul_left _
  · simp [hfield]

end Mbl.Sun.Sequence.Chain
