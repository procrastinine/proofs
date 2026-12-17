import Kpz.YangianBoundary.TwistEdge

/-!
# The transported spin is localized at the far end

For a Taylor order below the number of ordinary factors, successive
swaps remove any dependence on the initial gates. The remaining row
has bounded length and hence a uniform operator norm at every fixed
Taylor order.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic Kpz.Experiment

variable {N d L : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) (μ : ℝ)

variable [NeZero L] {x : Flows}

section Jets
open scoped Matrix.Norms.Operator

def terminal (L : ℕ) [NeZero L] (x : Flows) :=
  Plan.segment L ordinaryPlan (L - width x) L

lemma terminal_long (hx : width x + 2 ≤ L) : width x ≤ ordinary (terminal L x) := by
  simpa only [terminal,mul_one] using Plan.many (S:=ordinaryPlan) (R:=width x) (L:=L) ordinary_spacing
    (by simp [ordinaryPlan] : ordinaryPlan L ≠ none) le_rfl le_rfl (by omega)

lemma terminal_short (L : ℕ) [NeZero L] (x : Flows) :
    (terminal L x).length ≤ width x := (Plan.segment_length ..).trans (by omega)

lemma no_initial (hx : width x + 2 ≤ L) (A : One d) :
    far Q L x A = coefficients x (carry Q (terminal L x) (fun _ => loc 0 A)) := by
  have he : plain L = Plan.segment L ordinaryPlan 0 (L-width x) ++ terminal L x :=
    (Plan.segment_split L ordinaryPlan (Nat.zero_le _) (Nat.sub_le ..)).symm
  have hd := plain_sites L
  rw [he] at hd
  rw [far,coefficients,coefficients,he]
  refine sum_congr rfl fun n hn => ?_
  have hi := width_le.mp (le_refl (width x)) n hn
  have hc := truncate Q hd (f:=fun _ => loc 0 A) contDiff_const
    (fun j hj _ B => loc_comm (show (0:Fin L) ≠ j from
      fun h => not_probe _ (h.symm ▸ hj)) A B)
    (show n < ordinary (terminal L x) by have := terminal_long hx; omega)
  exact congrArg (fun X => x n • X) (hc n le_rfl)

lemma far_after (hx : width x + 2 ≤ L) (A : One d) :
    After (L-width x) (far Q L x A) := by
  rw [no_initial Q hx,coefficients]
  refine Avoid.sum _ _ fun n hn => Avoid.real ?_ _
  have hi := width_le.mp (le_refl (width x)) n hn
  obtain ⟨g,hg,he,hp,hw⟩ := propagates Q
    (Plan.distinct L ordinaryPlan (L-width x) L) (f:=fun _ => loc 0 A) contDiff_const
    (fun j hj _ B => loc_comm (show (0:Fin L) ≠ j from
      fun h => not_probe _ (h.symm ▸ hj)) A B)
    (show n < ordinary (terminal L x) by have := terminal_long hx; omega)
  intro j hj a b
  have hh : avoids d j g := by
    by_cases h : j = 0
    · exact h.symm ▸ hp
    exact hw j (fun hm => by have := Plan.node hm; omega) h (fun _ B => loc_comm (Ne.symm h) A B)
  rw [siteMU_E]
  exact (same_commute he hg (fun t => (hh t (eu a b)).symm)).symm.eq

end Jets

open scoped Matrix.Norms.L2Operator

def farCost (x : Flows) (A : One d) :=
  ∑ n ∈ x.support, |x n| * ∑ i ∈ range (n+1), (n.choose i:ℝ) *
    (rowCost Q 0 (width x) i * ‖A‖) * rowCost Q 0 (width x) (n-i)

lemma far_norm (hx : width x + 2 ≤ L) (A : One d) :
    ‖far Q L x A‖ ≤ farCost Q x A := by
  rw [no_initial Q hx,coefficients,farCost]
  have hr := row_norm Q 0 (Plan.binary (ordinary_values 0) L (L-width x) L) (terminal_short L x)
  refine (norm_sum_le ..).trans (sum_le_sum fun n _ => ?_)
  rw [norm_smul,Real.norm_eq_abs,jet_carry]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (sum_le_sum fun i _ => ?_)) (abs_nonneg _)
  refine (norm_mul_le ..).trans (mul_le_mul ((norm_nsmul_le ..).trans
    (mul_le_mul_of_nonneg_left ((norm_mul_le ..).trans
      (mul_le_mul (hr _) (Kpz.Experiment.norm_loc_op_le _ _) (norm_nonneg _)
        (zero_le_one.trans (rowCost_pos ..)))) (by positivity))) ?_ (norm_nonneg _)
    (mul_nonneg (by positivity) (mul_nonneg (zero_le_one.trans (rowCost_pos ..)) (norm_nonneg _))))
  change ‖star (jet (row Q (terminal L x)) (n-i))‖ ≤ _
  rw [norm_star]
  exact hr _

end Kpz.Yangian.BoundaryRow
