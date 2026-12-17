import Kpz.ModeExclusion.PulsePlanes

/-!
# Geometric control up to the delay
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

variable {L : ℝ}

lemma decay_nn (hL : 1 ≤ L) : 0 ≤ 1-1/L :=
  sub_nonneg.mpr ((div_le_iff₀ (zero_lt_one.trans_le hL)).2 (by simpa))

lemma decay_le (hL : 1 ≤ L) : 1-1/L ≤ 1 :=
  sub_le_self _ (one_div_nonneg.mpr (zero_le_one.trans hL))

lemma decay_sum (hL : 1 ≤ L) (m : ℕ) : ∑ i ∈ range m, (1-1/L)^i ≤ L := by
  have h := geom_sum_mul_neg (1-1/L) m
  rw [sub_sub_cancel,← mul_div_assoc,mul_one] at h
  rw [←div_le_one (zero_lt_one.trans_le hL),h]
  exact sub_le_self _ (pow_nonneg (decay_nn hL) _)

lemma delay_cost {Q : Mat ι} {q : Mat (Fin d)} (hL : 1 ≤ L)
    (hc : G.ChargeGate Q q ((1-1/L : ℝ) : ℂ)) (j : ℕ) :
    ‖G.bn Q (-(j:ℤ)) - G.bn Q 0‖ ≤ Real.sqrt (2*j/L) * normalizedHS Q := by
  have hd := zero_lt_one.trans_le hL
  have hi := inner_shift_power hc (G.bn_mem (Q := Q) 0) j
  rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul] at hi
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ -(1/L) by linarith [decay_nn hL]) j
  rw [←sub_eq_add_neg] at h
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (normalizedHS_nonneg _))
  rw [bn_translate G Q (-(j:ℤ)),norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, hi,
    Complex.ofReal_re, LinearIsometryEquiv.norm_map,mul_pow,Real.sq_sqrt (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (G.norm_bn_le (Q:=Q) 0) 2) (by positivity))
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg ‖G.bn Q 0‖)]

lemma planes_change (hL : 1 ≤ L) (hu : Regular H.Trow)
    (hc : ∀ k, G.ChargeGate (R.action (S.V.T k)) (S.V.T k) ((1-1/L : ℝ) : ℂ))
    (j : ℕ) :
    ‖planes S R W G H j - planes S R W G H 0‖ ≤ Real.sqrt (2*j/L) * amplitude S R W := by
  rw [planes,planes,←sum_sub_distrib, amplitude, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [Nat.cast_zero, neg_zero, feed_zero G H _ _ hu, mul_left_comm]
  exact (delayed_change G H _ _ hu _).trans (mul_le_mul_of_nonneg_left
    (delay_cost G hL (hc i) j) (normalizedHS_nonneg _))

lemma plane_prefix (hL : 1 ≤ L) (hu : Regular H.Trow)
    (hc : ∀ k, H.ChargeGate (W.action (S.V.T k)) (S.V.T k) ((1-1/L : ℝ) : ℂ))
    (hx : x ∈ HL (Set.Iic 0)) {m j : ℕ} (hm : m ≤ j) :
    ‖∑ i ∈ range m, ⟪x, Sh i (planes S R W G H j)⟫_ℂ‖ ≤
      L * (‖x‖ * amplitude S R W) := by
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (decay_sum hL m) (mul_nonneg (norm_nonneg _) (amplitude_nonneg S R W))))
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [planes_before S R W G H hu hc hx ((mem_range.mp hi).le.trans hm),
    norm_mul, norm_pow, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (decay_nn hL)]
  exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (planes_bound S R W G H hu _) (norm_nonneg _)))
    (pow_nonneg (decay_nn hL) _)

end Kpz.ModeExclusion.Quantum
