import Kpz.Profile.WaveUniformFiniteSite
import Kpz.Profile.ScatterLax
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Normalization of the finite line factors

The ratio of the two eigenvalues of a line factor is the Cayley
transform of a shifted spectral parameter. Its logarithm gives the
argument of a determinant-one site. The difference from the linear
argument is uniform on the lower half-disk as the width goes to zero.
-/

noncomputable section

open Matrix
open scoped ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {n : ℕ} {R : ℝ} {a : RowLabel} {w : ℂ}

def Small (R : ℝ) (a : RowLabel) : Prop :=
  |a.v*R| ≤ 1/2 ∧ a.r*|R| ≤ 1/2

def halfShift (R : ℝ) (a : RowLabel) (w : ℂ) :=
  Complex.I * R * a.r * w / (1 + (a.v*R:ℝ) * w) / 2

lemma Small.den (h : Small R a) (hw : ‖w‖ ≤ 1) :
    1/2 ≤ ‖1 + ((a.v*R:ℝ):ℂ)*w‖ := by
  have hh := norm_sub_le (1 + ((a.v*R:ℝ):ℂ)*w) (((a.v*R:ℝ):ℂ)*w)
  rw [add_sub_cancel_right,norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs] at hh
  linarith only [hh,(mul_le_of_le_one_right (abs_nonneg _) hw).trans h.1]

lemma Small.bound (h : Small R a) (hw : ‖w‖ ≤ 1) :
    ‖halfShift R a w‖ ≤ a.r * |R| := by
  have hd : 0 < ‖1 + ((a.v*R:ℝ):ℂ)*w‖ := (by norm_num : (0:ℝ) < 1/2).trans_le (h.den hw)
  rw [halfShift,norm_div,norm_div,norm_mul,norm_mul,norm_mul,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,abs_of_pos a.positive,
    Complex.norm_ofNat,div_le_iff₀ (by norm_num),div_le_iff₀ hd]
  have hp := mul_nonneg (abs_nonneg R) a.positive.le
  apply (mul_le_of_le_one_right hp hw).trans
  nlinarith only [mul_le_mul_of_nonneg_left (h.den hw) hp]

lemma log_regular {f : ℂ → ℂ} (hf : ContDiffOn ℂ 1 f Arc.lower)
    (h : ∀ w ∈ Arc.lower, ‖f w‖ ≤ 1/2) :
    ContDiffOn ℂ 1 (fun w => Complex.log (1 + f w)) Arc.lower := by
  intro w hw
  have hs : 1 + f w ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    rw [Complex.add_re,Complex.one_re]
    linarith only [(abs_le.mp ((Complex.abs_re_le_norm _).trans (h w hw))).1]
  exact (Complex.contDiffAt_log hs).comp_contDiffWithinAt w
    (contDiffWithinAt_const.add (hf w hw))

def Argument.rational (R : ℝ) (a : RowLabel) (h : Small R a) : Argument R where
  value w := Complex.log (1 + halfShift R a w) - Complex.log (1 + -halfShift R a w)
  slope := a.r
  measurable := by
    have hm : Measurable (halfShift R a) := by unfold halfShift; fun_prop
    exact (measurable_const.add hm).clog.sub (measurable_const.add hm.neg).clog
  regular := by
    have hn (w : ℂ) (hw : w ∈ Arc.lower) : ‖w‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using hw.1
    have hf : ContDiffOn ℂ 1 (halfShift R a) Arc.lower := by
      refine (ContDiffOn.div (by fun_prop) (by fun_prop) ?_).div_const _
      intro w hw
      exact norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans_le (h.den (hn w hw)))
    have hb (w : ℂ) (hw : w ∈ Arc.lower) := (h.bound (hn w hw)).trans h.2
    exact (log_regular hf hb).sub (log_regular hf.neg fun w hw => by
      simpa only [Pi.neg_apply,norm_neg] using hb w hw)
  zero := by simp [halfShift]
  derivative := by
    have h₀ : halfShift R a 0 = 0 := by simp [halfShift]
    have hi := hasDerivAt_id' (0:ℂ)
    have hd : HasDerivAt (halfShift R a) (Complex.I * R * a.r / 2) 0 := by
      have hh := ((hi.const_mul (Complex.I * R * a.r)).div
        ((hi.const_mul ((a.v*R:ℝ):ℂ)).const_add 1) (by simp)).div_const (2:ℂ)
      simpa only [mul_zero,add_zero,mul_one,zero_mul,sub_zero,one_pow,div_one] using! hh
    have hp : 1 + halfShift R a 0 ∈ Complex.slitPlane := by simp [h₀]
    have hm : 1 + -halfShift R a 0 ∈ Complex.slitPlane := by simp [h₀]
    convert ((hd.const_add 1).clog hp).sub ((hd.neg.const_add 1).clog hm) using 1
    simp only [Pi.neg_apply,h₀,neg_zero,add_zero,div_one]
    ring
  diameter t _ := by
    have he : conj (1 + halfShift R a t) = 1 + -halfShift R a t := by
      simp only [halfShift,map_add,map_one,map_mul,map_div₀,Complex.conj_I,
        Complex.conj_ofReal,map_ofNat]
      ring
    rw [Complex.sub_re,Complex.log_re,Complex.log_re,← he,Complex.norm_conj,sub_self]


private lemma log_error {u : ℂ} (hu : ‖u‖ ≤ 1/2) :
    ‖Complex.log (1 + u) - u‖ ≤ ‖u‖ ^ 2 := by
  have hd : (1 - ‖u‖)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  exact (Complex.norm_log_one_add_sub_self_le (hu.trans_lt (by norm_num))).trans
    ((div_le_iff₀ (by norm_num)).mpr (mul_le_mul_of_nonneg_left hd (sq_nonneg _)))

lemma rational_error (h : Small R a) (hw : ‖w‖ ≤ 1) :
    ‖(Argument.rational R a h).value w - Complex.I * R * a.r * w /
      (1 + (a.v*R:ℝ) * w)‖ ≤ 2 * (a.r * |R|)^2 := by
  let t := halfShift R a w
  have ht : ‖t‖ ≤ 1/2 := (h.bound hw).trans h.2
  have hl := log_error (u := -t) (by simpa using ht)
  rw [norm_neg] at hl
  have he : (Argument.rational R a h).value w - Complex.I * R * a.r * w /
      (1 + (a.v*R:ℝ) * w) = (Complex.log (1 + t) - t) - (Complex.log (1 + -t) - -t) := by
    change Complex.log (1 + t) - Complex.log (1 + -t) - _ = _
    unfold t halfShift
    ring
  rw [he]
  have hp := pow_le_pow_left₀ (norm_nonneg _) (h.bound hw) 2
  exact (norm_sub_le _ _).trans ((add_le_add (log_error ht) hl).trans (by
    rw [← two_mul]
    exact mul_le_mul_of_nonneg_left hp zero_le_two))

def patch (P : SquareMatrix n) (z : ℂ) :=
  Complex.exp (-z/n) • (1 + (Complex.exp z - 1) • P)

def prefactor (n : ℕ) (h : Small R a) (w : ℂ) :=
  Complex.exp (-(Argument.rational R a h).value w/n) /
    (((R:ℂ)*w)⁻¹ - a.upper)

lemma rational_ratio (h : Small R a) (hw : ‖w‖ ≤ 1) (hn : (R:ℂ)*w ≠ 0) :
    ((R:ℂ)*w)⁻¹ - a.upper ≠ 0 ∧
      Complex.exp ((Argument.rational R a h).value w) - 1 =
        (a.upper - a.lower) / (((R:ℂ)*w)⁻¹ - a.upper) := by
  let t := halfShift R a w
  have ht : ‖t‖ ≤ 1/2 := (h.bound hw).trans h.2
  have hp : 1 + t ≠ 0 := by
    intro he
    rw [eq_neg_of_add_eq_zero_right he,norm_neg,norm_one] at ht
    norm_num at ht
  have hm : 1 + -t ≠ 0 := by
    rw [← sub_eq_add_neg,sub_ne_zero]
    intro he
    rw [← he,norm_one] at ht
    norm_num at ht
  let d := 1 + ((a.v*R:ℝ):ℂ) * w
  have hd : d ≠ 0 := norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans_le (h.den hw))
  obtain ⟨hr,hw₀⟩ := mul_ne_zero_iff.mp hn
  have he : ((R:ℂ)*w)⁻¹ - a.upper = (1 + -t) * d / ((R:ℂ)*w) := by
    rw [RowLabel.upper]
    unfold t halfShift
    change _ = (1 + -(Complex.I * R * a.r * w / d / 2)) * d / _
    field_simp
    unfold d
    push_cast
    ring
  rw [he]
  refine ⟨div_ne_zero (mul_ne_zero hm hd) hn,?_⟩
  change Complex.exp (Complex.log (1 + t) - Complex.log (1 + -t)) - 1 = _
  rw [Complex.exp_sub,Complex.exp_log hp,Complex.exp_log hm,a.root_gap]
  field_simp
  unfold t halfShift
  change (1 + Complex.I * R * a.r * w / d / 2 - (1 + -(Complex.I * R * a.r * w / d / 2))) * d = _
  field_simp
  ring

theorem patch_factor (P : SquareMatrix n) (h : Small R a) (hw : ‖w‖ ≤ 1)
    (hn : (R:ℂ)*w ≠ 0) :
    patch P ((Argument.rational R a h).value w) =
      prefactor n h w • a.factor P (((R:ℂ)*w)⁻¹) := by
  obtain ⟨hp,he⟩ := rational_ratio h hw hn
  rw [patch,he,prefactor,RowLabel.factor,smul_add,smul_add,
    smul_smul,smul_smul,smul_smul,div_mul_cancel₀ _ hp]
  congr 2
  ring

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
