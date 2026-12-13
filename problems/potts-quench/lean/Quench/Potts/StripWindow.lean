module

public import Quench.Potts.Rectangles.SmallLevel
public import Quench.Three.Contour.HarmonicBox

/-!
# A zero-free rectangle whose height grows logarithmically

Control at the centre propagates through the middle half. In the two
remaining regions the product of two adjacent rows is close to one.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Set

/-- Open rectangle with horizontal edges at heights ±Y. -/
def window (a b Y : ℝ) := {z : ℂ | a < z.re ∧ z.re < b ∧ -Y < z.im ∧ z.im < Y}

variable {a b Y : ℝ} {z : ℂ}

theorem window_open : IsOpen (window a b Y) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)))

theorem window_convex : Convex ℝ (window a b Y) :=
  (convex_halfSpace_gt Complex.reLm.isLinear _).inter
    ((convex_halfSpace_lt Complex.reLm.isLinear _).inter
      ((convex_halfSpace_gt Complex.imLm.isLinear _).inter
        (convex_halfSpace_lt Complex.imLm.isLinear _)))

theorem window_im (h : z ∈ window a b Y) : |z.im| < Y :=
  abs_lt.mpr h.2.2

theorem window_le {A B : ℝ} (ha : A ≤ a) (hb : b ≤ B) (h : z ∈ window a b Y) :
    z ∈ window A B Y :=
  ⟨ha.trans_lt h.1,h.2.1.trans_le hb,h.2.2⟩

theorem window_centre (h : 0 < Y) : (1/2:ℂ) ∈ window (1/4) (3/4) Y := by
  norm_num [window]
  exact h

theorem window_zero (h : 0 < Y) : (0:ℂ) ∈ window (-(1/4)) (1/4) Y := by
  norm_num [window]
  exact h

theorem window_mirror (h : z ∈ window (-(1/4)) (5/4) Y) :
    reflect z ∈ window (-(1/4)) (5/4) Y := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  simp [window,reflect]
  exact ⟨by linarith, by linarith,h₃,h₄⟩

theorem window_wide (h : z ∈ window (-(1/4)) (5/4) Y) : z ∈ wideBand :=
  ⟨lt_trans (by norm_num) h.1,lt_trans h.2.1 (by norm_num)⟩

namespace RowLine

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n : ℕ} {l : ℝ}
  {L : RowLine C (finRotate n)} {P : Bulk l}

/-- Hypotheses for the logarithmic estimate on a single level. -/
structure Window (L : RowLine C (finRotate n)) (P : Bulk l) (Y : ℝ) : Prop where
  length : 0 < n
  count : q C = (2*cos l)^2
  ang : 0 ≤ l
  acute : l < π/2
  extend : P.Wide
  height : 0 < Y
  scale : L.small P * exp (π*Y) ≤ 1/64

namespace Window

variable (H : L.Window P Y)

include H

theorem pos : 0 < L.small P := L.small_pos P H.length H.count H.ang H.acute

theorem radius (h : |z.im| ≤ Y) : L.small P * exp (π*|z.im|) ≤ 1/64 :=
  le_trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h pi_pos.le)) H.pos.le) H.scale

theorem middle (hx : 1/4 ≤ z.re) (hx' : z.re ≤ 3/4) (hy : |z.im| ≤ Y) :
    ‖L.twice P z - 1‖ ≤ 1/4 := by
  have h := H.radius hy
  linarith [L.twice_interior P H.length H.count H.ang H.acute hx hx' (by linarith)]

theorem edge (hx : |z.re| ≤ 1/4) (hy : |z.im| ≤ Y) : ‖L.seam P z-1‖ ≤ 1/4 := by
  have he : 8 * exp (π*|z.im|) / n ≤ 1/8 := by
    have hf := mul_le_mul_of_nonneg_right (L.base_le_small P H.length H.count H.ang H.acute)
      (exp_pos (π*|z.im|)).le
    have hg := H.radius hy
    simp only [div_eq_mul_inv] at *
    linarith
  refine (L.seam_bound P H.extend H.length H.count H.ang H.acute hx).trans ?_
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 4)
    (by norm_num : (0:ℝ) ≤ 3)).trans (by norm_num)

theorem seam_ne (hx : |z.re| ≤ 1/4) (hy : |z.im| ≤ Y) : L.seam P z ≠ 0 := by
  have h := H.edge hx hy
  intro he
  rw [he,zero_sub,norm_neg,norm_one] at h
  linarith

theorem twice_ne (hz : z ∈ window (-(1/4)) (5/4) Y) : L.twice P z ≠ 0 := by
  have hy := (window_im hz).le
  obtain ⟨hx,hx',_⟩ := hz
  rcases le_total z.re (1/4) with h|h
  · have he := H.seam_ne (abs_le.mpr ⟨hx.le,h⟩) hy
    have hn := pow_ne_zero 2 he
    rw [← L.twice_seam P] at hn
    exact left_ne_zero_of_mul hn
  rcases le_total z.re (3/4) with h'|h'
  · have he := H.middle h h' hy
    intro hn
    rw [hn,zero_sub,norm_neg,norm_one] at he
    linarith
  have hh : |(z-1).re| ≤ 1/4 := by simp only [Complex.sub_re,Complex.one_re,abs_le];constructor <;> linarith
  have he := H.seam_ne hh (by simpa)
  have hn := pow_ne_zero 2 he
  rw [← L.twice_seam P, sub_add_cancel] at hn
  exact right_ne_zero_of_mul hn

end Window

end RowLine

end Quench.Potts
end
