import Kpz.ModeExclusion.PulsePlaneWindow
import Kpz.ModeExclusion.PulseGradient
import Kpz.Profile.ScatterMomentLag

/-!
# Uniform constants for rectangle spins

The scale in these estimates depends only on the physical spin.
Both auxiliary widths, including the height and the length of each
rectangle, can vary.
-/
noncomputable section

open Matrix Finset Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Braid
open Kpz.LaxFamily Kpz.Lax Kpz.Profile.Cut.Contact
open scoped Kronecker

namespace Kpz.ModeExclusion.Quantum

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {n d a b s t : ℕ} [NeZero d]
  (S : Kpz.LaxFamily.Setting n d) (R : RectangleModule ι d a s)
  (W : RectangleModule κ d b t) {D : Mat (ι × κ)} {v : ℝ}

open RectangleModule Kpz.Setting Kpz.Fibre Kpz.Profile.Cut
open scoped InnerProductSpace

variable (G : Gate ι d) (H : Gate κ d) {x : Hs d}
open Kpz.Profile.Optical

def spinFactor := 2 * Real.sqrt (S.V.cT * (d+1))

def pulseScale := max ((Real.sqrt (2*S.V.cT))⁻¹) ((n:ℝ) * (spinFactor S)^2)

omit [NeZero d] in
lemma pulseScale_pos : 0 < pulseScale S :=
  lt_of_lt_of_le (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (by norm_num) S.cV_pos)))
    (le_max_left _ _)

omit [NeZero d] in
lemma unscale {p q : ℝ} (h : Real.sqrt (2*S.V.cT) * p ≤ q) (hq : 0 ≤ q) :
    p ≤ pulseScale S * q := by
  rw [← le_inv_mul_iff₀ (Real.sqrt_pos.mpr (mul_pos (by norm_num) S.cV_pos))] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hq)

lemma spin_factor (ha : a < d) (j : Fin n) :
    normalizedHS (R.action (S.V.T j)) ≤ spinFactor S * halfWidth a s := by
  have ec : chi (S.V.T j) = S.V.cT := by
    apply Complex.ofReal_injective
    rw [←Microscopic.site_chi (S.V.herm j) 0,S.V.trace_orth,ite_eq_left rfl]
  have hS := S.cV_pos
  apply le_of_sq_le_sq _ (by unfold spinFactor halfWidth; positivity)
  rw [action_norm R ha S.two_le (S.V.herm j) (S.V.trace_T j),ec,
    rowVariance_factor,spinFactor,halfWidth,mul_pow,mul_pow,
    Real.sq_sqrt (by positivity)]
  have hu := (varianceRatio_upper S.two_le a).trans (by norm_num : (1:ℝ)/3 ≤ 1)
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hu (by positivity)) (by positivity)) hS.le) ?_
  have hs : (s:ℝ) ≤ (s:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide) s
  have he : (s:ℝ) ^ 2 ≤ ((s:ℝ) + a)^2 := by gcongr; exact le_add_of_nonneg_right (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ S.V.cT * d by positivity),
    mul_le_mul_of_nonneg_left he (show 0 ≤ S.V.cT * (d+1) by positivity)]

lemma amplitude_le (ha : a < d) (hb : b < d) :
    amplitude S R W ≤ pulseScale S * (halfWidth a s * halfWidth b t) := by
  have hs : 0 ≤ spinFactor S := by unfold spinFactor; positivity
  have hr : 0 ≤ halfWidth a s := by unfold halfWidth; positivity
  have hw : 0 ≤ halfWidth b t := by unfold halfWidth; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_max_right _ _ : (n:ℝ) * spinFactor S^2 ≤ pulseScale S) (by positivity))
  refine (sum_le_sum fun k _ => mul_le_mul (spin_factor S W hb k) (spin_factor S R ha k)
    (normalizedHS_nonneg _) (by positivity)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem regular_rectangle (hS : IsDefiningSU S) (ha : a ≤ d) (ha₁ : 1 ≤ a) (hs : 1 ≤ s)
    (u : ℝ) : Regular (R.realGate S hS ha ha₁ u).Trow :=
  Regular.row _ (R.realGate_localization S hS ha ha₁ hs u).tracial

lemma rectangle_eigen (hS : IsDefiningSU S) (ha : a < d) (ha₁ : 1 ≤ a)
    (u : ℝ) (k : Fin n) :
    (R.realGate S hS ha.le ha₁ u).ChargeGate (R.action (S.V.T k)) (S.V.T k)
      ((1-1/(halfWidth a s ^ 2 + u^2) : ℝ) : ℂ) := by
  rw [add_comm (halfWidth a s ^ 2)]
  exact row_charge R hS ha₁ ha (S.V.herm k) (S.V.trace_T k) u

end Kpz.ModeExclusion.Quantum
