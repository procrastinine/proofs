module

public import Kpz.Profile.WavePainleveIdentification
public import Kpz.Profile.WavePainlevePosSlope

/-!
# The logarithmic derivative of the stationary weight

The Hamiltonian has derivative minus the square of the scalar
solution. A one-unit secant estimate for its slope fixes the
integration constant at the right endpoint.
-/

@[expose] public section

noncomputable section

open Set Real Filter
open scoped Topology

namespace Kpz.Profile.Painleve.Evolution

variable {H F q v : ℝ → ℝ} {b : ℝ}

theorem weight_pos (hw : Weight q b H F) (s : ℝ) : 0 < F s := by
  obtain ⟨u,hu,hf⟩ := ((eventually_ge_atTop s).and
    (hw.normal.eventually_const_lt (show (0:ℝ) < 1 from zero_lt_one))).exists
  have hm : F u * exp (-(H s * u)) ≤ F s * exp (-(H s*s)) := by
    apply falling (f:=fun z => F z * exp (-(H s*z))) hu
    intro z hz
    have hh : H z ≤ H s := falling hz.1 (fun w _ => ⟨_,hw.first w,
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw.range.1) (sq_nonneg _)⟩)
    refine ⟨_,(hw.second z).mul (((hasDerivAt_id' z).const_mul (H s)).neg.exp),?_⟩
    simp only [Pi.neg_apply]
    linarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh)
      (mul_nonneg (hw.nonneg z) (exp_pos (-(H s*z))).le)]
  exact pos_of_mul_pos_left ((mul_pos hf (exp_pos _)).trans_le hm) (exp_pos _).le

variable (hq : HastingsMcLeod q v)
include hq

private lemma secant {s : ℝ} (hs : 1 ≤ s) : -v s ≤ q (s-1) := by
  have hm : ∀ z ∈ Icc (s-1) s, v z ≤ v s := by
    intro z hz
    apply growing hz.2
    intro u hu
    have := hq.positive u
    have : 0 ≤ u := (sub_nonneg.mpr hs).trans (hz.1.trans hu.1)
    exact ⟨_,hq.second u,by positivity⟩
  have h := estimate (f:=fun z => -q z) (c:=-v s) (sub_le_self s zero_le_one)
    (fun z hz => ⟨_,(hq.first z).neg.hasDerivWithinAt,neg_le_neg (hm z hz)⟩)
  rw [sub_sub_cancel,mul_one] at h
  linarith only [h,hq.positive s]

theorem hamiltonian (hw : Weight q 1 H F) (s : ℝ) :
    H s = v s^2-s*q s^2-q s^4 := by
  let A (z : ℝ) := v z^2-z*q z^2-q z^4
  have hd (z : ℝ) : HasDerivAt A (-(1:ℝ)*q z^2) z := by
    refine ((((hq.second z).pow 2).sub ((hasDerivAt_id' z).mul
      ((hq.first z).pow 2))).sub ((hq.first z).pow 4)).congr_deriv ?_
    simp only [Pi.pow_apply]
    ring
  have hn (z : ℝ) : 0 ≤ A z := by
    have hb := mul_le_mul_of_nonneg_right (hq.logSlope_bound z) (sq_nonneg (q z))
    rw [← mul_pow,hq.logSlope_mul,neg_sq] at hb
    unfold A
    linarith only [hb,sq_nonneg (q z ^ 2)]
  have ht : Tendsto A atTop (𝓝 0) := by
    have hh := (hq.vanishes_right.comp (tendsto_atTop_add_const_right _ (-1:ℝ)
      tendsto_id)).pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at hh
    refine squeeze_zero' (.of_forall hn) ?_ hh
    filter_upwards [eventually_ge_atTop (1:ℝ)] with z hz
    have he := pow_le_pow_left₀ (neg_nonneg.mpr (hq.nonpos z)) (secant hq hz) 2
    rw [neg_sq] at he
    simp only [Function.comp_apply,id_eq,←sub_eq_add_neg,A]
    linarith only [he,mul_nonneg (zero_le_one.trans hz) (sq_nonneg (q z)),
      sq_nonneg (q z^2)]
  exact congrFun (normalized_primitive (w:=fun z => -(1:ℝ)*q z^2)
    hw.first hd hw.logLimit ht) s

end Kpz.Profile.Painleve.Evolution
