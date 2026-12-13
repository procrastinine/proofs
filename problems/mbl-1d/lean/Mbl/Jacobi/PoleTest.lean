module

public import Mbl.Jacobi.PoleBounds
public import Mbl.Jacobi.Mahler

/-!
# A polynomial test for finite occupation alphabets

The test uses two fewer moments than twice the alphabet size. Its
constants are exponential in volume and polynomial in inverse separation
and inverse visibility for every fixed alphabet size.
-/

@[expose] public section
noncomputable section

open Finset Polynomial

namespace Mbl.Jacobi.Hermite

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {e d A B u : ι → ℝ} {s : Finset ℝ} {M L R D t : ℝ} {k : ℕ}

lemma numerator_product_degree (e d A B : ι → ℝ) (hk : k + 2 = 2 * s.card) :
    (∏ a ∈ s, numerator e d A B a).natDegree < (k+2) * Fintype.card ι := by
  have hs : s.Nonempty := card_pos.mp (by omega)
  refine (natDegree_prod_le ..).trans_lt ((sum_lt_sum_of_nonempty hs
    (fun a _ => numerator_degree e d A B a)).trans_eq ?_)
  rw [sum_const, smul_eq_mul, hk]
  ring

/-- A nonconstant occupation pattern is visible when for each possible
symbol some node has a different symbol and a sufficiently large double
pole. The node may depend on the symbol. -/
def Visible (d A : ι → ℝ) (s : Finset ℝ) (D : ℝ) : Prop :=
  ∀ a ∈ s, ∃ i, 1 ≤ D * (|d i - a| * |A i|)

omit [Nonempty ι] in
lemma Visible.witness (hv : Visible d A s D) (h : Separated e M L) (B : ι → ℝ) :
    ∀ a ∈ s, ∃ x, |x| ≤ M ∧ 1 ≤ D * L ^ 2 * |(numerator e d A B a).eval x| := by
  intro a ha
  obtain ⟨i, hi⟩ := hv a ha
  refine ⟨e i, h.inside i, ?_⟩
  rw [numerator_eval, abs_mul, abs_pow, abs_mul]
  refine (one_le_mul_of_one_le_of_one_le hi (one_le_pow₀ (h.mass i) (n := 2))).trans_eq ?_
  ring

def momentCost (m n k : ℕ) (M L R D : ℝ) :=
  testCost m (2*n) n (k+2) M L (D * L ^ 2) * (((k+2 : ℕ) : ℝ) * nodeCost n k M R) ^ m

/-- A quantitative nonvanishing theorem for signed double-pole sums.
No uniform lower bound on the amplitudes is assumed. -/
theorem moment_test (h : Separated e M L) (g : Controlled d A B u s R)
    (hD : 0 ≤ D) (hv : Visible d A s D)
    (hk : k + 2 = 2 * s.card) (ht : 0 ≤ t) (ht' : t ≤ 1) (hm : MomentBound e d A B u k t) :
    1 ≤ momentCost s.card (Fintype.card ι) k M L R D * t := by
  have := nodeCost_nonneg (Fintype.card ι) k h.radius R
  have hh := product_test h (by omega : 0 < k + 2)
    (by positivity : 0 ≤ D * L^2) (by positivity)
    (fun a _ => (numerator_degree e d A B a).le)
    (numerator_product_degree e d A B hk) (hv.witness h B) (hm.product h g ht ht' hk)
  rw [momentCost, mul_assoc]
  exact hh

end Mbl.Jacobi.Hermite
