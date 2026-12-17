import Kpz.ModeExclusion.PulseStability
import Kpz.Profile.ScatterGaugeZone

/-!
# Shifted phase costs determine the spatially averaged charge cost

The identity for a cosine weight involves two spacetime translates
and one pure translate. Thus comparison of signed products at two
resolutions still requires at most two Poisson lists.
-/
noncomputable section

open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell Kpz.Profile.Gauge
open scoped ProbabilityTheory NNReal ComplexConjugate

namespace Kpz.ModeExclusion

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
    {f g : ℝ × Ω → ℂ} {N x y t a : ℝ}
variable {d n : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η K H L δ u v A : ℝ}
  {C : Cutoff} {B : ℝ} {hb : UniformBounds C d B}
  {J : JointRows hS q Q κ}

omit [IsMarkovKernel κ] in
lemma moving_unimodular (J : JointRows hS q Q κ) (N x t : ℝ) :
    Unimodular (J.dynamics N x t) := by
  have hw := J.frequency
  exact ⟨by unfold JointRows.dynamics Angle.unit; fun_prop, fun _ => Angle.norm_unit _⟩

lemma unit_square (z : ℂ) (hz : ‖z‖ = 1) : ‖1-z‖^2 = 2*(1-z.re) := by
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_one,
    Complex.normSq_eq_norm_sq,one_mul,Complex.conj_re,hz]
  ring

theorem spatial_expense (J : JointRows hS q Q κ) (hn : 0 < N) (x : ℝ) :
    Integrable (deviation (J.dynamics N x 0)) (brillouin ⊗ₘ κ) ∧
    expense κ N (J.dynamics N x 0) ≤ 4*x^2+8 := by
  let F := J.dynamics N x 0
  have hf := moving_unimodular J N x 0
  have ho : Unimodular (1 : ℝ × Ω → ℂ) := ⟨measurable_const,fun _ => norm_one⟩
  have ht : ∀ᵐ p ∂brillouin, |p| ≤ 1/N^2 → fibreError κ 1 F p ≤ 4*x^2*N^4*Dk p^2 := by
    filter_upwards [ae_brillouin] with p hp _
    have hm : |p| / 2 ≤ Dk p := by
      apply le_trans _ (Dk_ge_abs_jordan hp.2)
      have hr : 1/2 ≤ 2/π := (le_div_iff₀ pi_pos).mpr (by linarith [pi_lt_four])
      linarith only [mul_le_mul_of_nonneg_right hr (abs_nonneg p)]
    have hm' : p^2 ≤ 4*Dk p^2 := by
      have h := pow_le_pow_left₀ (by positivity) hm 2
      rw [div_pow,sq_abs] at h
      linarith
    refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
      (integrable_const (4*x^2*N^4*Dk p^2)) (.of_forall fun z => ?_)).trans_eq (by simp)
    change ‖1-F (p,z)‖^2 ≤ _
    rw [unit_square _ (hf.unit _)]
    simp only [JointRows.dynamics,zero_mul,add_zero,Angle.unit,Complex.exp_ofReal_mul_I_re]
    nlinarith only [one_sub_sq_div_two_le_cos (x:=x*(-(N^2)*p)),
      mul_le_mul_of_nonneg_left hm' (show 0 ≤ x^2*N^4 by positivity)]
  have he : deviation F = fun p => cutDensity 1 F p / 2 := by
    funext p
    rw [deviation,Gauge.cutDensity,Pi.one_apply,unit_square _ (hf.unit _)]
    ring
  obtain ⟨hi,hc⟩ := cutError ho hf zero_lt_one hn (show 0 ≤ 4*x^2 by positivity) ht
  change Integrable (deviation F) _ ∧ expense κ N F ≤ _
  unfold expense
  rw [he,integral_div,div_right_comm]
  unfold cutVariance at hc
  exact ⟨hi.div_const 2,by linarith⟩

def weightedCost (κ : Kernel ℝ Ω) (N : ℝ) (w : ℝ → ℝ) (f : ℝ × Ω → ℂ) :=
  (∫ p, w p.1 * deviation f p ∂brillouin ⊗ₘ κ) / N^2

def shiftCos (N x k : ℝ) := cos (x*(-(N^2)*k))

omit [IsMarkovKernel κ] in
lemma cosine_difference (J : JointRows hS q Q κ) (N x : ℝ) (f : ℝ × Ω → ℂ)
    (p : ℝ × Ω) :
    shiftCos N x p.1 * deviation f p =
      (deviation (J.dynamics N x 0 * f) p + deviation (J.dynamics N (-x) 0 * f) p)/2 -
      deviation (J.dynamics N x 0) p := by
  simp only [shiftCos,deviation,Pi.mul_apply,JointRows.dynamics,zero_mul,add_zero,
    neg_mul,Complex.mul_re,Angle.unit,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,Real.cos_neg,Real.sin_neg]
  ring

omit [IsMarkovKernel κ] in
lemma cosine_weighted (J : JointRows hS q Q κ) (N x : ℝ) (f : ℝ × Ω → ℂ)
    (hp : Integrable (deviation (J.dynamics N x 0 * f)) (brillouin ⊗ₘ κ))
    (hm : Integrable (deviation (J.dynamics N (-x) 0 * f)) (brillouin ⊗ₘ κ))
    (hs : Integrable (deviation (J.dynamics N x 0)) (brillouin ⊗ₘ κ)) :
    weightedCost κ N (shiftCos N x) f =
      (expense κ N (J.dynamics N x 0*f) + expense κ N (J.dynamics N (-x) 0*f))/2 -
        expense κ N (J.dynamics N x 0) := by
  unfold weightedCost expense
  simp_rw [cosine_difference J N x f]
  have hs' : Integrable (fun p => deviation (J.dynamics N x 0 * f) p +
      deviation (J.dynamics N (-x) 0 * f) p) (brillouin ⊗ₘ κ) := hp.add hm
  rw [integral_sub (hs'.div_const _) hs,integral_div,integral_add hp hm]
  ring

end Kpz.ModeExclusion
