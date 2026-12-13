module

public import Quench.Protocol.ThermalTrace
public import Mathlib.Tactic.FieldSimp

/-!
# A one-sided cost of a rare outcome

The pointwise estimate splits pairs of eigenvalues at a chosen
likelihood ratio. It gives an exponential lower bound for every
test that has a fixed chance of success in a nearby state, without
a commutativity assumption.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Protocol.GibbsPair


open Real

variable {J K : Type*} [Fintype J] [Fintype K] (G : GibbsPair J K)

/-- The two masses of squared matrix elements of a test. -/
def rightMass (v : J × K → ℂ) := ∑ t, G.q t.2 * ‖v t‖^2

def contrast (t : J × K) :=
  G.weight t * ‖G.overlap t‖^2 * (exp (G.logRatio t) - 1 - G.logRatio t)

theorem unit_mass : ∑ t, G.weight t * ‖G.overlap t‖^2 = 1 := by
  simp only [Fintype.sum_prod_type, weight, ← mul_sum, G.row, mul_one, G.prepared_mass]

theorem contrast_sum : ∑ t, G.contrast t = G.entropy := by
  simp only [contrast, entropy, mul_sub, mul_one, mul_neg, sum_sub_distrib, sum_neg_distrib,
    mass_transport, sub_self, zero_sub]

theorem contrast_nonneg (t : J × K) : 0 ≤ G.contrast t :=
  mul_nonneg (mul_nonneg (G.weight_nonnegative _) (sq_nonneg _))
    (by linarith [Real.add_one_le_exp (G.logRatio t)])

private theorem likelihood_bound {p q a b t : ℝ} (hp : 0 < p) (hq : 0 < q)
    (ht : 0 < t) (z : ℝ) (he : p * Real.exp z = q) :
    p*a*b ≤ (p*a^2 + p*b^2)/16 + (4/t) * (p*a^2*(exp z-1-z)) +
      4*exp (t+1) * (q*b^2) := by
  rcases le_total (-z) (t+1) with hl|hl
  · have hx : p ≤ exp (t+1) * q := by
      rw [← he, mul_left_comm, ← exp_add]
      exact le_mul_of_one_le_right hp.le (one_le_exp_iff.mpr (by linarith))
    have hi : 0 ≤ (4/t) * (p*a^2*(exp z-1-z)) :=
      mul_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith [add_one_le_exp z]))
    nlinarith only [hi, mul_nonneg hp.le (sq_nonneg b),
      mul_nonneg hp.le (sq_nonneg (a-8*b)), mul_le_mul_of_nonneg_right hx (sq_nonneg b)]
  · have hx : 4 ≤ 4/t * (exp z-1-z) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ht]
      linarith [exp_pos z]
    nlinarith only [mul_nonneg hp.le (sq_nonneg a), mul_nonneg hp.le (sq_nonneg (b-8*a)),
      mul_le_mul_of_nonneg_right hx (show 0 ≤ p*a^2 by positivity),
      show 0 ≤ exp (t+1) * (q*b^2) by positivity]

theorem test_bound {v : J × K → ℂ} (hv : ∀ j, ∑ k, ‖v (j,k)‖^2 ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    ‖G.reading v 0‖ ≤ 1/8 + 4/t * G.entropy + 4*exp (t+1) * G.rightMass v := by
  rw [G.reading_zero]
  refine (norm_sum_le _ _).trans ?_
  have h (i : J × K) :
      ‖(G.p i.1 : ℂ) * G.overlap i * v i‖ ≤
        (G.weight i * ‖G.overlap i‖^2 + G.weight i * ‖v i‖^2)/16 +
          4/t * G.contrast i + 4*exp (t+1) * (G.q i.2 * ‖v i‖^2) := by
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg (G.positive i.1).le]
    apply likelihood_bound (G.positive _) (G.reference _) ht
    rw [logRatio, exp_log (div_pos (G.reference _) (G.positive _)),
      mul_div_cancel₀ _ (G.positive _).ne']
  refine (sum_le_sum fun i _ => h i).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← sum_div, sum_add_distrib,
    ← mul_sum, ← mul_sum, contrast_sum, unit_mass, rightMass]
  linarith [G.bounded_test hv]

theorem rare_outcome {v : J × K → ℂ} (hv : ∀ j, ∑ k, ‖v (j,k)‖^2 ≤ 1)
    (h : 1/2 ≤ ‖G.reading v 0‖) :
    (1/16) * exp (-(33 + 32 * G.entropy)) ≤ G.rightMass v := by
  have hd := G.entropy_nonnegative
  have ht : 0 < 32 * (1 + G.entropy) := by positivity
  have hh := G.test_bound hv ht
  have hr : 4 / (32 * (1 + G.entropy)) * G.entropy ≤ 1/8 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ ht]
    linarith
  rw [show 33 + 32 * G.entropy = 32 * (1 + G.entropy) + 1 by ring,
    exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  linarith

end Quench.Protocol.GibbsPair
end
