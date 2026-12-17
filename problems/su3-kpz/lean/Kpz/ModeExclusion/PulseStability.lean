import Kpz.Profile.ScatterGaugeCurrent

/-!
# Stability of the integrated angular cost

A small error in a phase can be multiplied by a contraction before
taking a shifted covariance. This places the bound for a signed list
on the same measure as the bare Hamiltonian evolution.
-/
noncomputable section

open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell Kpz.Profile.Gauge
open scoped ProbabilityTheory NNReal ComplexConjugate

namespace Kpz.ModeExclusion

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
    {f g : ℝ × Ω → ℂ} {N x y t a : ℝ}

lemma angle_difference {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (ha : 0 < a) :
    |(1-(z*w).re) - (1-z.re)| ≤ a*(1-z.re)+(1+a⁻¹)*(1-w.re) := by
  have he : ((1-z)*(1-w)).re = 1-z.re-w.re+(z*w).re := by
    rw [show (1-z)*(1-w) = 1-z-w+z*w by ring,Complex.add_re,Complex.sub_re,
      Complex.sub_re,Complex.one_re]
  have h := Complex.abs_re_le_norm ((1-z)*(1-w))
  rw [he,norm_mul,abs_le] at h
  have hy : ‖1-z‖*‖1-w‖ ≤ a*(1-z.re)+a⁻¹*(1-w.re) := by
    rw [←div_eq_inv_mul,add_div' _ _ _ ha.ne',le_div_iff₀ ha]
    nlinarith only [sq_nonneg (a*‖1-z‖-‖1-w‖),loss_upper hw,
      mul_le_mul_of_nonneg_left (loss_upper hz) (sq_nonneg a)]
  have hw' := (Complex.re_le_norm w).trans hw
  rw [abs_le,add_mul]
  constructor <;> linarith only [h.1,h.2,hy,hw']

omit [MeasurableSpace Ω] in
lemma deviation_nonnegative (hf : ∀ p, ‖f p‖ ≤ 1) (p : ℝ × Ω) :
    0 ≤ deviation f p :=
  div_nonneg (sub_nonneg.mpr ((Complex.re_le_norm _).trans (hf p))) (sq_nonneg _)

omit [IsMarkovKernel κ] in
theorem expense_stable
    (hf : ∀ p, ‖f p‖ ≤ 1) (hg : ∀ p, ‖g p‖ ≤ 1)
    (hi : Integrable (deviation f) (brillouin ⊗ₘ κ))
    (hj : Integrable (deviation g) (brillouin ⊗ₘ κ))
    (hk : Integrable (deviation (f*g)) (brillouin ⊗ₘ κ)) (N : ℝ) (ha : 0 < a) :
    |expense κ N (f*g)-expense κ N f| ≤
      a*expense κ N f+(1+a⁻¹)*expense κ N g := by
  have hh (p : ℝ × Ω) : ‖deviation (f*g) p-deviation f p‖ ≤
      a*deviation f p+(1+a⁻¹)*deviation g p := by
    simp only [deviation,Pi.mul_apply,Real.norm_eq_abs]
    rw [←sub_div,abs_div,abs_of_nonneg (sq_nonneg (Dk p.1)),
      ←mul_div_assoc,←mul_div_assoc,←add_div]
    exact div_le_div_of_nonneg_right (angle_difference (hf p) (hg p) ha) (sq_nonneg _)
  unfold expense
  rw [←sub_div,abs_div,abs_of_nonneg (sq_nonneg N),←mul_div_assoc,←mul_div_assoc,
    ←add_div,←integral_sub hk hi,←integral_const_mul,←integral_const_mul,
    ←integral_add (hi.const_mul _) (hj.const_mul _),←Real.norm_eq_abs]
  exact div_le_div_of_nonneg_right (norm_integral_le_of_norm_le
    ((hi.const_mul _).add (hj.const_mul _)) (.of_forall hh)) (sq_nonneg _)

omit [IsMarkovKernel κ] in
theorem deviation_integrable_mul
    (hf : ∀ p, ‖f p‖ ≤ 1) (hg : ∀ p, ‖g p‖ ≤ 1)
    (hi : Integrable (deviation f) (brillouin ⊗ₘ κ))
    (hj : Integrable (deviation g) (brillouin ⊗ₘ κ))
    (hm : Measurable (f*g)) :
    Integrable (deviation (f*g)) (brillouin ⊗ₘ κ) := by
  have hd : Measurable (deviation (f*g)) :=
    (measurable_const.sub (Complex.measurable_re.comp hm)).div
      ((Dk_continuous.measurable.comp measurable_fst).pow_const 2)
  refine ((hi.add hj).const_mul 2).mono' hd.aestronglyMeasurable (.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (deviation_nonnegative (f:=f*g) (fun u => by
    rw [Pi.mul_apply,norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hf u)).trans (hg u)) _)]
  simp only [deviation,Pi.mul_apply,Pi.add_apply]
  rw [←add_div,←mul_div_assoc]
  exact div_le_div_of_nonneg_right (loss_pair (hf p) (hg p)).1 (sq_nonneg _)

end Kpz.ModeExclusion
