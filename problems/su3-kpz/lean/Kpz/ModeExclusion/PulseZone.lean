import Kpz.ModeExclusion.PulseResolution

/-!
# Weighted error at the reference resolution

Subtracting the quadratic majorant before using the unweighted
estimate leaves a residual with zero leading coefficient. The
factor paid for the leading coefficient is exactly the grid mass.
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

lemma mesh_integrable (m j : ℕ) : Integrable (meshWeight m j) brillouin :=
  (integrable_const (1:ℝ)).mono' (mesh_measurable m j).aestronglyMeasurable
    (.of_forall fun k => by rw [Real.norm_of_nonneg (mesh_nonneg _ _ _)]; exact mesh_le _ _ _)

theorem weighted_zone {r h A B e : ℝ} {g : ℝ → ℝ}
    (hr : 0 < r) (hh : 0 < h) (hA : 0 ≤ A) (hB : 0 ≤ B) (he : 0 ≤ e)
    (hg : Measurable g) (m : ℕ)
    (hc : ∀ᵐ k ∂brillouin, |g k| ≤ 4 ∧ (|k| ≤ r →
      |g k| ≤ A*Dk k^2 + e ∧ |g k| ≤ B*Dk k^2)) :
    (∫ k, meshWeight m 1 k*(g k / Dk k^2) ∂brillouin) ≤
      A*(m:ℝ)⁻¹+B*h+4*e/h+16/r := by
  let c (k : ℝ) := max (|g k|-A*Dk k^2) 0
  have hm : Measurable c :=
    (hg.abs.sub (measurable_const.mul (Dk_continuous.measurable.pow_const 2))).max measurable_const
  have hb (k : ℝ) : 0 ≤ c k := le_max_right _ _
  have hl (k : ℝ) : c k ≤ |g k| :=
    max_le (sub_le_self _ (by positivity)) (abs_nonneg _)
  have hd : ∀ᵐ k ∂brillouin, |0-c k| ≤ 4 ∧ (|k| ≤ r →
      |0-c k| ≤ 0*Dk k^2 + e ∧ |0-c k| ≤ B*Dk k^2) := by
    filter_upwards [hc] with k hk
    rw [zero_sub,abs_neg,abs_of_nonneg (hb _),zero_mul,zero_add]
    refine ⟨(hl k).trans hk.1,fun hkr => ⟨?_,(hl k).trans (hk.2 hkr).2⟩⟩
    exact max_le (by linarith only [(hk.2 hkr).1]) he
  have hi : Integrable (fun k => 0/Dk k^2) brillouin := by simp
  obtain ⟨hj,hj'⟩ := phase_zone_error hr hh le_rfl hB he hi hm.aemeasurable hd
  simp only [zero_div,integral_zero,zero_sub,abs_neg,zero_mul,zero_add] at hj'
  have ht (k : ℝ) : ‖meshWeight m 1 k*(g k/Dk k^2)‖ ≤
      A*meshWeight m 1 k+c k / Dk k^2 := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (mesh_nonneg _ _ _),abs_div,
      abs_of_nonneg (sq_nonneg (Dk k))]
    have h₁ : |g k| / Dk k^2 ≤ A+c k/Dk k^2 := by
      by_cases hu : Dk k = 0
      · simpa [hu] using hA
      rw [add_div' _ _ _ (pow_ne_zero 2 hu),div_le_div_iff_of_pos_right (sq_pos_of_ne_zero hu)]
      linarith only [show |g k|-A*Dk k^2 ≤ c k from le_max_left _ _]
    refine (mul_le_mul_of_nonneg_left h₁ (mesh_nonneg _ _ _)).trans ?_
    rw [mul_add,mul_comm _ A]
    exact add_le_add_right (mul_le_of_le_one_left (div_nonneg (hb k) (sq_nonneg _))
      (mesh_le m 1 k)) _
  have hs : Integrable (fun k => A*meshWeight m 1 k+c k/Dk k^2) brillouin :=
    ((mesh_integrable m 1).const_mul A).add hj
  refine (le_abs_self _).trans ?_
  rw [←Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hs (.of_forall ht)).trans ?_
  rw [integral_add ((mesh_integrable m 1).const_mul A) hj,integral_const_mul,mesh_integral]
  linarith only [(le_abs_self _).trans hj']

end Kpz.ModeExclusion

