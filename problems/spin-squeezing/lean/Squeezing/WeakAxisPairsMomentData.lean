module

public import Squeezing.WeakAxisPairsMomentSquare

@[expose] public section

/-!
# Summing diagonal energies

The comparison involves only the diagonal blocks of the interaction.
A charge term in each block can be summed exactly because the charge
commutes with all spin projections.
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

variable {R d : ℝ}

/-- The assumptions used by the deficit estimates. The shift a makes
the energy positive, d bounds each diagonal interaction block, and R
is the comparison constant between spin loss and exchange energy. -/
structure Data (H K : Op N) (R a d : ℝ) : Prop where
  scale : 0 ≤ R
  offset : 0 ≤ a
  diagonal : 0 ≤ d
  symmetric : H.toLinearMap.IsSymmetric
  band : Band 2 H
  invariant : Commute (casimir N) K
  positive : ∀ v, 0 ≤ expval K v
  lower : ∀ v, expval K v ≤ 2*expval H v + a*‖v‖^2
  loss : ∀ v, expval (GraphDynamics.loss N) v ≤ R*expval K v
  sector : ∀ l (v : Space N), P N l v = v →
    expval H v ≤ expval K v + d*((l+1)*‖v‖^2 + ‖jz N v‖^2/N)

theorem energy_sum (hc : Commute (casimir N) K) (v : Space N) :
    (∑ i ∈ range (N+1), expval K (P N i v)) = expval K v := by
  have he (i : ℕ) : expval K (P N i v) = (⟪v,P N i (K v)⟫_ℂ).re := by
    rw [expval,←mul_apply_eq_comp,←(P_commute i hc).eq,mul_apply_eq_comp,
      P_hermitian,P_id]
  simp only [he,←Complex.re_sum,←inner_sum,GraphSpin.P_expand]
  rfl

theorem charge_sum (v : Space N) :
    (∑ i ∈ range (N+1), ‖jz N (P N i v)‖^2) = ‖jz N v‖^2 := by
  have he (i : ℕ) : jz N (P N i v) = P N i (jz N v) := by
    rw [←mul_apply_eq_comp,←(P_commute i (Rotational.total_spin N).z).eq,mul_apply_eq_comp]
  simp only [he,GraphDynamics.resolution]

namespace Data
variable (s : Data H K R a d)
include s

theorem cost_nn (v : Space N) : 0 ≤ cost H a v := by
  unfold cost
  linarith only [s.lower v,s.positive v,mul_nonneg s.offset (sq_nonneg ‖v‖)]

theorem row (v : Space N) (i : ℕ) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) :
    c*cost H a (P N i v) ≤
      expval K (P N i v) + a*‖P N i v‖^2 +
        d*((c*(i+1))*‖P N i v‖^2 + ‖jz N (P N i v)‖^2/N) := by
  have hn := s.diagonal
  have ha := s.offset
  have he := s.positive (P N i v)
  have hq : 0 ≤ ‖jz N (P N i v)‖^2/N := by positivity
  unfold cost
  linarith only [mul_le_mul_of_nonneg_left (s.sector i _ (P_id i v)) hc,
    mul_le_mul_of_nonneg_right hc' he,
    mul_le_mul_of_nonneg_right hc' (mul_nonneg hn hq),
    mul_le_mul_of_nonneg_right hc' (mul_nonneg ha (sq_nonneg ‖P N i v‖))]

theorem sum_rows (v : Space N) (c : ℕ → ℝ) (hc : ∀ i, 0 ≤ c i) (hc' : ∀ i, c i ≤ 1) :
    (∑ i ∈ range (N+1), c i*cost H a (P N i v)) ≤
      expval K v + a*‖v‖^2 +
        d*(GraphDynamics.moment (fun i => c i*(i+1)) v + ‖jz N v‖^2/N) := by
  refine (sum_le_sum (s:=range (N+1)) fun i _ => s.row v i (hc i) (hc' i)).trans_eq ?_
  simp only [sum_add_distrib,←mul_sum,←sum_div,energy_sum s.invariant,GraphDynamics.resolution,
    charge_sum,GraphDynamics.moment]

theorem root_error (v : Space N) :
    |(⟪shifted N 1 v,H v⟫_ℂ).re-expval H (root N 1 v)| ≤
      10*(expval K v + a*‖v‖^2 + d*(‖v‖^2 + ‖jz N v‖^2/N)) := by
  have hu := s.sum_rows v (fun i => ((i:ℝ)+1)⁻¹) (fun _ => by positivity)
    (fun i => inv_le_one_of_one_le₀ (by simp))
  simp only [GraphDynamics.moment,inv_mul_cancel₀ (by positivity : ((_:ℕ):ℝ)+1 ≠ 0),
    one_mul,GraphDynamics.resolution] at hu
  exact (root_bound s.symmetric s.band s.cost_nn v).trans
    (mul_le_mul_of_nonneg_left hu (by norm_num))

theorem linear_error (v : Space N) :
    |(⟪shifted N 1 v,shifted N 1 (H v)⟫_ℂ).re-expval H (shifted N 1 v)| ≤
      10*(expval K v + a*‖v‖^2 + d*(expval (shifted N 1) v + ‖jz N v‖^2/N)) := by
  have hu := s.sum_rows v (fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl)
  rw [shifted,form_weight]
  simp only [one_mul] at hu
  exact (linear_bound s.symmetric s.band s.cost_nn v).trans
    (mul_le_mul_of_nonneg_left hu (by norm_num))

end Data
end Moment

end Pairs
end Squeezing.WeakAxis
