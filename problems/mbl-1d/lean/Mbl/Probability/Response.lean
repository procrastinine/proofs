module

public import Mbl.Probability.Kernel
public import Mbl.Probability.Disorder

/-!
# First and second parameter responses of energy levels

A difference of two energies factors through a transition and an overlap.
Differentiate that identity in another parameter and eliminate the original
energy difference. The resulting kernel has finite rank and its diagonal
is the mixed second derivative. The elimination uses no inverse overlaps,
no spectral gaps and no bound on the derivative of an eigenvector.
-/

@[expose] public section
noncomputable section

open Finset MeasureTheory
open scoped ENNReal

namespace Mbl.Probability

variable {X 𝕜 : Type*} [RCLike 𝕜]

/-- All tests may be made simultaneously, without counting the witnesses
over a fixed value of the parameter s. -/
theorem KernelRank.sublevel_measure {K : X → X → 𝕜} {n : ℕ} (hr : KernelRank K n)
    (s g : X → ℝ) (hc : ∀ x y, ‖K x y‖ * |s x - s y| ≤ |g x - g y|)
    {μ : Measure ℝ} {q : ℝ → ℝ≥0∞} (hμ : IntervalBound μ q)
    (c : ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    μ (s '' {x | |g x - c| ≤ δ ∧ η ≤ ‖K x x‖}) ≤ 2 * n * q (8 * δ / η) := by
  let E := {x | |g x - c| ≤ δ ∧ η ≤ ‖K x x‖}
  have hx (x y : E) : ‖K x y‖ * |s x - s y| ≤ 2 * δ := by
    refine (hc _ _).trans ((abs_sub_le _ c _).trans ?_)
    rw [two_mul, abs_sub_comm c]
    exact add_le_add x.property.1 y.property.1
  obtain ⟨_, ht, _, he⟩ := (hr.pullback (Subtype.val : E → X)).cover
    (fun x => s x) hδ hη (fun x => x.property.2) hx
  have eq : s '' E = Set.range (fun x : E => s x) := by ext; simp
  have h := hμ.of_cover (by positivity) ht he
  rw [show 2 * (4 * δ / η) = 8 * δ / η by ring, Nat.cast_mul, Nat.cast_ofNat] at h
  rw [← eq] at h
  exact h

/-- A collection of levels e at fields s, together with their first
derivatives a in another direction. R and M are the overlap and directional
matrix element. S and N are their derivatives in that other direction. -/
structure Response (𝕜 : Type*) [RCLike 𝕜] (s e a : X → ℝ) (D : ℕ) where
  R : X → X → 𝕜
  M : X → X → 𝕜
  S : X → X → 𝕜
  N : X → X → 𝕜
  unit : ∀ x, R x x = 1
  bound : ∀ x y, ‖R x y‖ ≤ 1
  energy : ∀ x y, ((s x - s y : ℝ) : 𝕜) * M x y = ((e x - e y : ℝ) : 𝕜) * R x y
  rate : ∀ x y, ((s x - s y : ℝ) : 𝕜) * N x y =
    ((a x - a y : ℝ) : 𝕜) * R x y + ((e x - e y : ℝ) : 𝕜) * S x y
  rankR : KernelRank R D
  rankM : KernelRank M D
  rankS : KernelRank S D
  rankN : KernelRank N D

namespace Response

variable {s e a : X → ℝ} {D : ℕ} (P : Response 𝕜 s e a D)

/-- Cross-multiply before differentiating the quotient of the direction
and the overlap. This is defined even at zero overlap. -/
def second (x y : X) : 𝕜 :=
  P.N x y * P.R x y - P.M x y * P.S x y

theorem second_identity (x y : X) :
    ((s x - s y : ℝ) : 𝕜) * P.second x y =
      ((a x - a y : ℝ) : 𝕜) * P.R x y ^ 2 := by
  rw [second, mul_sub, ← mul_assoc, ← mul_assoc, P.rate, P.energy]
  ring

lemma rank_second : KernelRank P.second (2 * D ^ 2) := by
  rw [two_mul, sq]
  exact (P.rankN.mul P.rankR).sub (P.rankM.mul P.rankS)

variable {μ : Measure ℝ} {q : ℝ → ℝ≥0∞} {δ η : ℝ}

/-- The value test uses the first response on the diagonal. -/
theorem value_measure (hμ : IntervalBound μ q) (c : ℝ) (hδ : 0 < δ) (hη : 0 < η) :
    μ (s '' {x | |e x - c| ≤ δ ∧ η ≤ ‖P.M x x‖}) ≤
      2 * D * q (8 * δ / η) := by
  refine P.rankM.sublevel_measure s e ?_ hμ c hδ hη
  intro x y
  rw [mul_comm, ← RCLike.norm_ofReal (K := 𝕜), ← norm_mul, P.energy, norm_mul,
    RCLike.norm_ofReal]
  exact mul_le_of_le_one_right (abs_nonneg _) (P.bound x y)

/-- The derivative test uses the mixed second response on the diagonal. -/
theorem derivative_measure (hμ : IntervalBound μ q) (c : ℝ) (hδ : 0 < δ) (hη : 0 < η) :
    μ (s '' {x | |a x - c| ≤ δ ∧ η ≤ ‖P.second x x‖}) ≤
      4 * (D : ℝ≥0∞) ^ 2 * q (8 * δ / η) := by
  have h (x y) : ‖P.second x y‖ * |s x - s y| ≤ |a x - a y| := by
    rw [mul_comm, ← RCLike.norm_ofReal (K := 𝕜), ← norm_mul, P.second_identity, norm_mul,
      RCLike.norm_ofReal, norm_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) (P.bound x y))
  refine (P.rank_second.sublevel_measure s a h hμ c hδ hη).trans_eq ?_
  push_cast
  ring

end Response

end Mbl.Probability
