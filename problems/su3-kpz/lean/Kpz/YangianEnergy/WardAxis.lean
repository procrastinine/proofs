import Kpz.YangianEnergy.WardPair
import Kpz.YangianEnergy.ProbeCost

/-!
# Conservation of the ordered spin in the bulk

At a fixed point of the hierarchy the Gibbs generator and the charge
in the commutator can be different. The commutator has exponentially
small canonical covariance with every observable in the central cells,
up to the polynomial cost of the ordered spin and of the boost.
-/

noncomputable section

open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Setting Kpz.ThermalHierarchy
open scoped Topology Matrix.Norms.L2Operator

namespace Kpz.Yangian

open Periodic Cells Kpz.ThermalState Kpz.ThermalState.Block

variable {N d m n L : ℕ} [NeZero d] [NeZero L] {G : LieAlg N} {V : Rep G (Fin d)}
    {h : Two d} {q : One d} {σ : ℝ} {v : Fin N → ℝ}

variable [NeZero m] {x : Flows} {s r : ℕ}

namespace RationalSquare

variable (Q : RationalSquare V) (v : Fin N → ℝ)

theorem axis_ward (hx : width x ≤ m) {j : ℕ} (hj : 2*j+2 < m) :
    ∃ D : BufferRate, ∀ {L s : ℕ} [NeZero L] {A : Obs d (m*L)},
      Middle m L s A →
      ‖canonical (Q.flow (m*L) x) A
        (adM (ordered V (V.act v) (m*L)) (Q.chargeAt (m*L) j))‖ ≤
        D.bound s (m*L) * ‖A‖ := by
  obtain ⟨C,hc,hf⟩ := Q.free_norm j
  obtain ⟨E,he⟩ := Q.ordered_decay hx v
  obtain ⟨B,ρ,hb,hp,hr,hd⟩ := Q.boundary_decay hx
  have hw := (width_single j).trans (show j+2 ≤ m by omega)
  let P := ‖(Q.localTerm hw).bond‖
  let U := orderedCost V (V.act v)
  have hu : 0 ≤ U := by unfold U orderedCost; positivity
  have hP : 0 ≤ P := norm_nonneg _
  let D : BufferRate := ⟨B*2*U*C,ρ,2+(2*j+1),by positivity,hp,hr⟩
  refine ⟨D.plus (E.times (P+C) (2*j+1)),?_⟩
  intro L s inst A ha
  have hL : 4 ≤ L := by have := ha.fits; have := ha.positive; omega
  have hl := hL.trans (Nat.le_mul_of_pos_left L (NeZero.pos m))
  have hj' := (show j+2 ≤ m by omega).trans (Nat.le_mul_of_pos_right m (NeZero.pos L))
  let Y := ordered V (V.act v) (m*L)
  let F := Q.freeCharge hl j
  let M := Q.chargeAt (m*L) j
  let R := M-F
  have hI (a : Fin N) : Commute R (charge (V.T a)) := by
    rw [← V.act_single]
    exact (Q.chargeAt_direction j _).sub_left (Q.free_spin hl _ _)
  have hF : ‖F‖ ≤ C * ((m*L:ℕ):ℝ)^(2*j+1) := hf hl
  have hM : ‖M‖ ≤ P * ((m*L:ℕ):ℝ)^(2*j+1) := by
    have h := Q.flow_norm hw hL
    rw [Q.flow_axis,mul_comm (L:ℝ)] at h
    have hz : 1 ≤ ((m*L:ℕ):ℝ) := by exact_mod_cast NeZero.pos (m*L)
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hP)
    exact (Nat.cast_le.mpr (Nat.le_mul_of_pos_left L (NeZero.pos m))).trans
      (le_self_pow₀ hz (by omega))
  have hR : ‖R‖ ≤ (P+C) * ((m*L:ℕ):ℝ)^(2*j+1) := by
    rw [add_mul]
    exact (norm_sub_le ..).trans (add_le_add hM hF)
  have hz₁ : ‖canonical (Q.flow (m*L) x) A (adM Y F)‖ ≤ D.bound s (m*L) * ‖A‖ := by
    have h := hd ha hj (Q.free_ordered hl hj' v)
    have hW : ‖adM Y F‖ ≤ 2*(U*((m*L:ℕ):ℝ)^2) * (C * ((m*L:ℕ):ℝ)^(2*j+1)) :=
      (norm_comm_le ..).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (ordered_norm V (V.act v) _) (by norm_num))
        hF (norm_nonneg F) (by positivity))
    exact h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW (by positivity))
      (norm_nonneg _)).trans_eq (by simp only [D,BufferRate.bound,pow_add]; ring))
  have hz₂ : ‖canonical (Q.flow (m*L) x) A (adM R Y)‖ ≤
      (E.times (P+C) (2*j+1)).bound s (m*L) * ‖A‖ := by
    rw [BufferRate.times_eq _ (by positivity)]
    exact (he ha hj (Q.free_difference hl hj') hI).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (E.nonneg ..)) (norm_nonneg _))
  have heq : adM Y M = adM Y F - adM R Y := by
    rw [ad_skew R Y, sub_neg_eq_add, ← map_add]
    unfold R
    rw [add_sub_cancel]
  rw [heq,map_sub]
  refine (norm_sub_le ..).trans ((add_le_add hz₁ hz₂).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (D.plus_le _ _) (norm_nonneg _)

end RationalSquare
end Kpz.Yangian
