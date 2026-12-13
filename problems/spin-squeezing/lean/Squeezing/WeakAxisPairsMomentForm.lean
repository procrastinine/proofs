module

public import Squeezing.WeakAxisPairsMomentData

@[expose] public section

/-!
# Testing the energy bound at two weights

Testing the energy inequality on the square root of the shifted
deficit bounds its second moment. Testing it again on the full
shifted deficit controls the exchange energy of the weighted state.
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} {b : ℕ} {g a h : ℝ} {v w : Space N}

namespace Pairs
open Radius (occ occ_star occ_eval occ_sq occ_nn occ_commute number number_eval number_nn move)
open GibbsSymmetry (mul_scalar scalar_mul)
variable {W : Mat N} {i j k l : Fin N} {ℓ : ℝ}


namespace Moment
open GraphDynamics
open GraphSpin (P P_hermitian P_commute Band)
variable {H K : Op N} {C : ℝ}

variable {R d L Λ : ℝ}
namespace Data
variable (s : Data H K R a d)
include s

theorem deficit (v : Space N) :
    expval (shifted N 1) v ≤ ‖v‖^2 + R*expval K v := by
  rw [shifted_form]
  linarith only [s.loss v]

theorem lower_bound (v : Space N) : -a*‖v‖^2 ≤ expval H v := by
  linarith only [s.cost_nn v,show cost H a v = expval H v + a*‖v‖^2 from rfl]

theorem square (v : Space N) :
    ‖shifted N 1 v‖^2 ≤
      ((1+R*a)*‖v‖+2*R*‖H v‖)*‖shifted N 1 v‖ +
      20*R*(expval K v+a*‖v‖^2+d*(‖v‖^2 + ‖jz N v‖^2/N)) := by
  have hh := s.deficit (root N 1 v)
  have hk := s.lower (root N 1 v)
  rw [root_form zero_le_one,root_norm zero_le_one] at hh
  rw [root_norm zero_le_one] at hk
  have hd : expval (shifted N 1) v ≤ ‖v‖ * ‖shifted N 1 v‖ :=
    re_inner_le v (shifted N 1 v)
  have hR := s.scale
  have ha := s.offset
  linarith only [hh,mul_le_mul_of_nonneg_left hk hR,
    mul_le_mul_of_nonneg_left (abs_le.mp (s.root_error v)).1 hR,
    mul_le_mul_of_nonneg_left (re_inner_le (shifted N 1 v) (H v)) hR,
    mul_le_mul_of_nonneg_left hd (show 0 ≤ 1+R*a by positivity)]

theorem weighted (v : Space N) :
    expval K (shifted N 1 v) ≤
      2*‖shifted N 1 v‖*‖shifted N 1 (H v)‖ + a*‖shifted N 1 v‖^2 +
      20*(expval K v+a*‖v‖^2+d*(expval (shifted N 1) v + ‖jz N v‖^2/N)) := by
  linarith only [s.lower (shifted N 1 v),(abs_le.mp (s.linear_error v)).1,
    re_inner_le (shifted N 1 v) (shifted N 1 (H v))]

theorem mean (hv : ‖v‖ ≤ 1) (he : expval H v ≤ 0) :
    expval K v ≤ a ∧ expval (shifted N 1) v ≤ 1+R*a := by
  have hv' : ‖v‖^2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) hv 2
  have hk : expval K v ≤ a := by
    linarith only [s.lower v,he,mul_le_mul_of_nonneg_left hv' s.offset]
  exact ⟨hk,(s.deficit v).trans (add_le_add hv' (mul_le_mul_of_nonneg_left hk s.scale))⟩

end Data
end Moment

end Pairs
end Squeezing.WeakAxis
