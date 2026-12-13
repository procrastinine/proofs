module

public import Mbl.Counting.ScaleDecay
public import Mbl.Counting.EnergySchmidtBox

/-!
# A quantitative estimate for the mean Schmidt weight of quasimodes

A finite box whose left-energy transfer obeys the comparison bound
at time T inherits the decay from the scalar recursion. No choice of
basis is built into the transfer bound. We may test any unitary with
a small mean residual, including every energy eigenbasis.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.ScaleDecay

open Matrix Real Mbl.Counting.EnergySchmidt
open scoped Matrix.Norms.L2Operator

variable {b : ℝ → ℝ} {q C T B η : ℝ} {k : ℕ}

/-- The mean residual may be replaced by any upper bound η ≤ 1.
The interaction across the cut has norm at most B. -/
theorem schmidt (hq : 0 ≤ q) (h₁q : q < 1) (hC : 0 ≤ C) (h₁ : b 1 ≤ 1)
    (hs : ∀ d u : ℝ, 2 ≤ d → 1 ≤ u → b (d^k * u) ≤ q*b u + C/d)
    (hm : AntitoneOn b (Set.Ici 1)) (hk : 0 < k) (hT : 1 ≤ T) (X : Box B)
    (ht : ∀ R : ℝ, 1 ≤ R → X.toQuasimodeBox.p T R ≤ (1+R^2) * (b (√T) + 4/T))
    {U : Matrix (X.L × X.R) (X.L × X.R) ℂ}
    (hu : U ∈ unitary (Matrix (X.L × X.R) (X.L × X.R) ℂ))
    (E : X.L × X.R → ℝ) (he : meanResidual X.H U E ≤ η) (hη : η ≤ 1) :
    meanWeight U ≤ (√(10*prefactor q C k) + 2*(1+B)) *
      exp (-(rate q k/4) * √(log T)) + η*T/4 := by
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  refine mean hq h₁q hC h₁ hs hm hk hT ht ?_
  intro r hr
  refine (mean_bound X.hH X.hp X.hq X.m X.n X.bound hu hT₀ hr E).trans ?_
  refine add_le_add (add_le_add le_rfl
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he hT₀.le) (by norm_num))) ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) hr.le

/-- Finite-box form at observation time T and length L. No bound on
the residuals is imposed. The selected transfer radius increases with
L, and is the same for all bases at this cut. -/
theorem finite {A c L : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ c) (hT : 0 < T)
    (X : Box B) (ht : ∀ R : ℝ, 1 ≤ R → X.toQuasimodeBox.p T R ≤
      (1+R^2) * (A * exp (-c * √(log L))))
    {U : Matrix (X.L × X.R) (X.L × X.R) ℂ}
    (hu : U ∈ unitary (Matrix (X.L × X.R) (X.L × X.R) ℂ))
    (E : X.L × X.R → ℝ) :
    meanWeight U ≤ (√(10*A) + 2*B) * exp (-(c/4) * √(log L)) +
      (T/4 + 2)*meanResidual X.H U E := by
  let η := meanResidual X.H U E
  let z := c/4 * √(log L)
  have hz : 0 ≤ z := by unfold z; positivity
  have he : 0 ≤ η := by
    refine div_nonneg (Finset.sum_nonneg fun i _ => ?_) (by positivity)
    exact Mbl.Probability.Packet.size_nonneg _
  have hp : X.toQuasimodeBox.p T (2*exp z) ≤
      (1+(2*exp z)^2) * (A * exp (-(4*z))) := by
    rw [show -(4*z) = -c * √(log L) by unfold z; ring]
    exact ht _ (by linarith [one_le_exp hz])
  have h := mean_of_transfer (B := B+η-1) (W := meanWeight U) (η := η) (T := T)
    ha hz hp (fun r hr => by
      rw [show 1+(B+η-1) = B+η by ring]
      exact mean_bound X.hH X.hp X.hq X.m X.n X.bound hu hT hr E)
  rw [neg_mul]
  change meanWeight U ≤ (√(10*A) + 2*B) * exp (-z) + (T/4 + 2)*η
  have hx : exp (-z) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hz)
  linarith only [h,mul_le_of_le_one_right he hx]

/-- At time proportional to length the residual term grows at most
linearly with the size of the clean interval. -/
theorem length {A c L a : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ c) (hL : 1 ≤ L) (hT : 0 < T)
    (hat : T ≤ a * L)
    (X : Box B) (ht : ∀ R : ℝ, 1 ≤ R → X.toQuasimodeBox.p T R ≤
      (1+R^2) * (A * exp (-c * √(log L))))
    {U : Matrix (X.L × X.R) (X.L × X.R) ℂ}
    (hu : U ∈ unitary (Matrix (X.L × X.R) (X.L × X.R) ℂ))
    (E : X.L × X.R → ℝ) :
    meanWeight U ≤ (√(10*A) + 2*B) * exp (-(c/4) * √(log L)) +
      (a/4 + 2)*L*meanResidual X.H U E := by
  refine (finite ha hc hT X ht hu E).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (by linarith) ?_))
  exact div_nonneg (Finset.sum_nonneg fun _ _ => Mbl.Probability.Packet.size_nonneg _)
    (by positivity)

end Mbl.Counting.ScaleDecay
