import Kpz.ModeExclusion.PulseGeometric

/-!
# Spatial covariance of the delayed plane contraction

The sum before the delay costs one geometric series. After the delay
the future is estimated by the invariant-sector resolvent, with no
factor depending on the delay.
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

lemma mixed_bound (hS : IsDefiningSU S) (ha : a ≤ d) (ha₁ : 1 ≤ a)
    (hb : b ≤ d) (hb₁ : 1 ≤ b) :
    Real.sqrt (2*S.V.cT) * normalizedHS (mixed S R W) ≤ 2*halfWidth a s*halfWidth b t := by
  refine ((mixed_invariant hS R W ha hb).norm_le (mixed_zero_trace S R W ha) hS ha).trans ?_
  rw [mixed_bracket hS R W ha hb, normalizedHS_sub_rev]
  exact (front_radius R ha ha₁).commutator (back_radius W hb hb₁)

variable (hS : IsDefiningSU S) (ha : a ≤ d) (ha₁ : 1 ≤ a) (hb : b ≤ d) (hb₁ : 1 ≤ b)
    (hw : 2*halfWidth b t ≤ halfWidth a s)
    (hp : Product (directed G H) R W v) (hu : Regular H.Trow)
    (hL : 1 ≤ halfWidth b t ^ 2 + v^2)
    (hc : ∀ k, H.ChargeGate (W.action (S.V.T k)) (S.V.T k)
      ((1-1/(halfWidth b t ^ 2 + v^2) : ℝ) : ℂ))
    (hx : x ∈ HL (Set.Iic 0))

include hS ha ha₁ hb hb₁ hw hp hu hL hc hx

lemma plane_suffix (j m : ℕ) :
    S.V.cT * ‖∑ i ∈ range m, ⟪x, Sh ((j+i:ℕ):ℤ) (planes S R W G H j)⟫_ℂ‖ ≤
      (halfWidth b t ^ 2 + v^2) * (‖x‖ * (4*normalizedHS (mixed S R W))) := by
  simp_rw [planes_after S R W G H hu hc hx,← Finset.mul_sum]
  have h := hp.window hS ha ha₁ hb hb₁ hw (mixed_invariant hS R W ha hb)
    (mixed_zero_trace S R W ha) hx m
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (decay_nn hL),norm_inv,show ‖(2:ℂ)‖ = 2 by norm_num]
  have hδ := pow_le_one₀ (n := j) (decay_nn hL) (decay_le hL)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hδ (by positivity)) (norm_nonneg _)) S.cV_pos.le).trans ?_
  linarith only [h]

theorem plane_window (j m : ℕ) :
    S.V.cT * ‖∑ i ∈ range m, ⟪x, Sh i (planes S R W G H j)⟫_ℂ‖ ≤
      (halfWidth b t ^ 2 + v^2) * (‖x‖ *
        (S.V.cT * amplitude S R W + 4*normalizedHS (mixed S R W))) := by
  have h₁ := fun {l : ℕ} (hl : l ≤ j) => mul_le_mul_of_nonneg_left
    (plane_prefix S R W G H hL hu hc hx hl) S.cV_pos.le
  have h₂ := plane_suffix S R W G H hS ha ha₁ hb hb₁ hw hp hu hL hc hx j
  rcases le_total m j with hm|hm
  · have h := h₂ 0
    rw [range_zero,sum_empty,norm_zero,mul_zero] at h
    linarith only [h,h₁ hm]
  · rw [show m = j + (m-j) by omega,sum_range_add]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) S.cV_pos.le).trans ?_
    linarith only [h₁ le_rfl, h₂ (m-j)]

end Kpz.ModeExclusion.Quantum
