module

public import Kpz.Profile.WavePainleveTiltFlow
public import Kpz.Profile.WavePainleveEnclosure

/-!
# Uniform bounds on the boundary terms in the unweighted height
-/

@[expose] public section

noncomputable section

open Set Filter Real MeasureTheory
open scoped Topology Interval

namespace Kpz.Profile.Painleve.Tilt

variable (T : Tilt) {y s u : ℝ}

lemma P_nonneg (hy : 0 ≤ y) (s : ℝ) : 0 ≤ T.P y s :=
  mul_nonneg ((T.pair hy).left s) ((T.pair hy).right s)

lemma p_nonneg (y s : ℝ) : 0 ≤ T.p y s :=
  mul_nonneg (T.scalar.positive s).le (by positivity)

lemma R_nonneg (hy : 0 ≤ y) (s : ℝ) : 0 ≤ T.R y s := by
  have h := T.pair hy
  exact mul_nonneg (T.scalar.positive s).le
    (sub_nonneg.mpr (pow_le_pow_left₀ (h.right s) (h.ordered T.scalar hy s) 2))

lemma R_le (y s : ℝ) : T.R y s ≤ T.p y s :=
  mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg (T.Y y s)]) (T.scalar.positive s).le

lemma G_left (hy : 0 ≤ y) (hu : 36 ≤ u) : T.G y (-u) ≤ tailExp 1 u := by
  have h := T.pair hy
  have hs : -u ≤ -8 := by linarith
  refine ((T.cumulative hy).before h T.scalar hs).trans ?_
  apply (h.rate T.scalar (k:=1) hs (fun x hx => T.scalar.left hx.2)).trans
  refine (mul_le_mul_of_nonneg_right (h.unit T.scalar (-8)) (exp_pos _).le).trans ?_
  rw [one_mul]
  exact exp_le_exp.mpr (by linarith only [hu])

lemma E_left (hy : y ∈ Icc (0:ℝ) 1) (hu : 36 ≤ u) : T.E y (-u) ≤ 0 := by
  have he : -u+3*y^2-2*T.q (-u)^2 ≤ 0 := by
    linarith only [hu,pow_le_pow_left₀ hy.1 hy.2 2,sq_nonneg (T.q (-u))]
  have hg := (T.cumulative hy.1).nonneg (T.pair hy.1) (-u)
  unfold E
  linarith only [mul_nonpos_of_nonpos_of_nonneg he (T.P_nonneg hy.1 (-u)),hg,
    mul_nonneg hy.1 (T.R_nonneg hy.1 (-u))]

private lemma linear_decay (hu : 36 ≤ u) :
    (u+10)*tailExp 3 u ≤ 100*tailExp 1 u := by
  have h : u+10 ≤ 100*exp (2*(u-36)) := by linarith only [hu,add_one_le_exp (2*(u-36))]
  refine (mul_le_mul_of_nonneg_right h (tail_pos 3 u).le).trans ?_
  rw [mul_assoc, tailExp, tailExp, ← exp_add]
  apply le_of_eq
  ring_nf

lemma E_right (hy : y ∈ Icc (0:ℝ) 1) (hu : 36 ≤ u) :
    -(100*tailExp 1 u) ≤ T.E y u + 2*u - 6*y^2 := by
  have h := T.pair hy.1
  have ha : y ∈ Icc (0:ℝ) 2.31 := ⟨hy.1,by linarith only [hy.2]⟩
  have ht := tail_pos 3 u
  have hp : 1 - tailExp 3 u ≤ T.P y u := by
    unfold P
    linarith only [h.right_product T.scalar curve_verified ha hu,ht]
  have hr : T.R y u ≤ tailExp 3 u := by
    have hh : T.p y u ≤ 1/10^22 * tailExp 3 u :=
      h.product_derivative T.scalar curve_verified ha hu
    linarith only [T.R_le y u,hh,ht]
  have hg := (T.cumulative hy.1).after h T.scalar curve_verified ha hu
  have hq : T.q u ≤ tailExp 3 u := by
    have hh : tailExp 6 u ≤ tailExp 3 u := exp_le_exp.mpr (by linarith only [hu])
    linarith only [curve_verified.right T.scalar hu,hh,ht]
  have hq' : T.q u ^ 2 * T.P y u ≤ tailExp 3 u := by
    have h₁ : T.P y u ≤ 1 := h.unit T.scalar u
    have h₂ : T.q u ≤ 1 := hq.trans (tail_le_one (by norm_num) hu)
    have h₃ := mul_le_mul_of_nonneg_left h₂ (T.scalar.positive u).le
    linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (T.q u)),h₃,hq]
  have hb := mul_le_mul_of_nonneg_left hp (show 0 ≤ u+3*y^2 by linarith [sq_nonneg y])
  have hc := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy.1 hy.2 2) ht.le
  have hd := mul_le_mul_of_nonneg_right hy.2 (T.R_nonneg hy.1 u)
  unfold E
  linarith only [linear_decay hu,ht,hq',hg,hb,hc,hd,hr]

end Kpz.Profile.Painleve.Tilt
