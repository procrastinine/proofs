module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.DSlope

/-!
# A logarithmic direction at vanishing width

A divided difference removes the apparent singularity at zero.
This makes the first-order logarithmic argument continuous jointly
in width, detuning and spectral parameter, including at the zero
spectral parameter.
-/

@[expose] public section

noncomputable section

open Filter Metric Set
open scoped Topology ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Disk

def ratio (t : ℂ) := Complex.log (1+t) - Complex.log (1 + -t)

def vector (v : ℝ) (z : ℂ) := Complex.I * z / (1 + v*z) / 2

def angle (v r : ℝ) (z : ℂ) := ratio (r * vector v z)

def direction (v r : ℝ) (z : ℂ) :=
  vector v z * dslope ratio 0 (r * vector v z)

lemma exact_angle (v r : ℝ) (z : ℂ) : r * direction v r z = angle v r z := by
  have h := sub_smul_dslope ratio 0 (r * vector v z)
  have h₀ : ratio 0 = 0 := by simp [ratio]
  rw [sub_zero,smul_eq_mul,h₀,sub_zero] at h
  exact (mul_assoc _ _ _).symm.trans h

lemma ratio_zero : HasDerivAt ratio 2 0 := by
  have h := hasDerivAt_id' (0:ℂ)
  have hp : 1 + (0:ℂ) ∈ Complex.slitPlane := by simp
  have hm : 1 + -(0:ℂ) ∈ Complex.slitPlane := by simp
  simpa [ratio,one_add_one_eq_two] using! ((h.const_add 1).clog hp).sub
    ((h.neg.const_add 1).clog hm)

lemma direction_zero (z : ℂ) : direction 0 0 z = Complex.I*z := by
  simp [direction,dslope_same,ratio_zero.deriv,vector]

lemma direction_continuous (z : ℂ) :
    ContinuousAt (fun p : (ℝ × ℝ) × ℂ => direction p.1.1 p.1.2 p.2) ((0,0),z) := by
  have hh : ContinuousAt (fun p : (ℝ × ℝ) × ℂ => vector p.1.1 p.2) ((0,0),z) := by
    unfold vector
    exact ((continuousAt_const.mul continuousAt_snd).div
      (continuousAt_const.add (continuousAt_fst.fst.ofReal.mul continuousAt_snd))
      (by simp)).div_const _
  have hu : ContinuousAt (fun p : (ℝ × ℝ) × ℂ => (p.1.2:ℂ) * vector p.1.1 p.2) ((0,0),z) :=
    continuousAt_fst.snd.ofReal.mul hh
  refine hh.mul (ContinuousAt.comp ?_ hu)
  simpa only [Complex.ofReal_zero,zero_mul] using! continuousAt_dslope_same.mpr ratio_zero.differentiableAt

variable {R v r : ℝ} {z : ℂ}

structure Fits (R v r : ℝ) : Prop where
  width : 0 < r
  pitch : |v| * R ≤ 1/2
  thin : r * R ≤ 1/2

lemma Fits.denominator (h : Fits R v r) (hz : ‖z‖ ≤ R) :
    1/2 ≤ ‖1 + v*z‖ := by
  have hx := norm_sub_le (1+(v:ℂ)*z) ((v:ℂ)*z)
  rw [add_sub_cancel_right,norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs] at hx
  linarith only [hx,h.pitch,mul_le_mul_of_nonneg_left hz (abs_nonneg v)]

lemma Fits.vector_bound (h : Fits R v r) (hz : ‖z‖ ≤ R) : ‖vector v z‖ ≤ R := by
  have hh := h.denominator hz
  have hp := (norm_nonneg _).trans hz
  rw [Disk.vector,norm_div,norm_div,norm_mul,Complex.norm_I,one_mul,Complex.norm_ofNat,
    div_le_iff₀ (by norm_num),div_le_iff₀ (by linarith only [hh])]
  nlinarith only [hz,mul_le_mul_of_nonneg_left hh hp]

lemma Fits.local_norm (h : Fits R v r) (hz : ‖z‖ ≤ R) :
    ‖(r:ℂ) * vector v z‖ ≤ 1/2 := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.width]
  exact (mul_le_mul_of_nonneg_left (h.vector_bound hz) h.width.le).trans h.thin

lemma Fits.analytic (h : Fits R v r) (hz : ‖z‖ ≤ R) :
    DifferentiableAt ℂ (angle v r) z := by
  have hd : DifferentiableAt ℂ (fun z => (r:ℂ) * vector v z) z := by
    have hi := (hasDerivAt_id' z).differentiableAt
    refine (((hi.const_mul Complex.I).div ((hi.const_mul (v:ℂ)).const_add 1)
      ?_).div_const 2).const_mul _
    exact norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans_le (h.denominator hz))
  have hs (y : ℂ) (hy : ‖y‖ ≤ 1/2) : 1 + y ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    rw [Complex.add_re,Complex.one_re]
    linarith only [(abs_le.mp ((Complex.abs_re_le_norm _).trans hy)).1]
  have hb := h.local_norm hz
  exact ((hd.const_add 1).clog (hs _ hb)).sub
    ((hd.neg.const_add 1).clog (hs _ (by rw [Pi.neg_apply,norm_neg]; exact hb)))

private lemma log_size {u : ℂ} (hu : ‖u‖ ≤ 1/2) : ‖Complex.log (1 + u)‖ ≤ 2 * ‖u‖ := by
  have hd : (1 - ‖u‖)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  have hb := (Complex.norm_log_one_add_sub_self_le (hu.trans_lt (by norm_num))).trans
    ((div_le_iff₀ (by norm_num)).mpr (mul_le_mul_of_nonneg_left hd (sq_nonneg _)))
  have hc := norm_add_le (Complex.log (1+u)-u) u
  rw [sub_add_cancel] at hc
  nlinarith only [hb,hc,mul_le_mul_of_nonneg_right hu (norm_nonneg u),norm_nonneg u]

theorem Fits.bound (h : Fits R v r) (hz : ‖z‖ ≤ R) :
    ‖direction v r z‖ ≤ 4 * R := by
  have hb := h.local_norm hz
  have hp := log_size (u := -((r:ℂ)*vector v z)) (by simpa only [norm_neg] using hb)
  rw [norm_neg] at hp
  have hd : ‖(r:ℂ)*direction v r z‖ ≤ 4 * ‖(r:ℂ)*vector v z‖ := by
    rw [exact_angle,angle,ratio]
    exact (norm_sub_le _ _).trans ((add_le_add (log_size hb) hp).trans (by linarith))
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.width] at hd
  apply le_of_mul_le_mul_left _ h.width
  refine hd.trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h.vector_bound hz) (by norm_num : (0:ℝ) ≤ 4)) h.width.le

end Kpz.Profile.UniformColour.Certificate.Square.Disk
