module

public import Mbl.Heisenberg.Control
public import Mbl.Limits.LocalSpectrumLimit

/-!
# Normalization and order of the thermal limits

Real Gibbs autocorrelations converge locally uniformly in time.
The limiting connected correlation is continuous, so the triangular
integral is an ordinary finite integral. It is the limit of the finite
Gibbs measurements and takes values between zero and one.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.LateTime MeasureTheory Filter
open scoped Topology ENNReal Matrix.Norms.L2Operator

open Mbl.Counting Mbl.Limits

variable (W : ℝ) {ω : ℤ → ℝ} (β : ℝ) {B : ℝ}

namespace Thermal

lemma vector_spin_le (Λ : Finset ℤ) (ω : ℤ → ℝ) :
    ‖vector (H Λ W ω) β (centered (H Λ W ω) β (Z Λ 0))‖^2 ≤ 1 := by
  have hh := H_selfAdjoint Λ W ω
  rw [← Dynamics.autocorrelation_zero (dynamics hh),← correlation_eq hh (Z_selfAdjoint _ _),
    correlation_expand hh]
  refine (sub_le_self _ (sq_nonneg _)).trans ?_
  exact (Complex.re_le_norm _).trans ((gibbs_norm_le hh _ _).trans (uncentered_norm _ _ _ _))

lemma finite_in_unit (Λ : Finset ℤ) (ω : ℤ → ℝ) {T : ℝ} (hT : 0 < T) :
    triangular (finite Λ W ω β) T ∈ Set.Icc (0:ℝ) 1 := by
  have hh := H_selfAdjoint Λ W ω
  rw [finite,correlation_eq hh (Z_selfAdjoint _ _),Block.triangular_mean]
  exact ⟨sq_nonneg _,(pow_le_pow_left₀ (norm_nonneg _)
    ((dynamics hh).mean_bound hT _) 2).trans (vector_spin_le W β Λ ω)⟩

end Thermal

variable (hB : 0 ≤ B) (hω : ∀ i, |ω i| ≤ B)

include hB hω

theorem thermalCorr_uniform :
    TendstoLocallyUniformly (fun Λ => Thermal.finite Λ W ω β) (thermalCorr W ω β) atTop := by
  obtain ⟨D,_,hd⟩ := Thermal.finite_error W β hB
  refine Metric.tendstoLocallyUniformly_iff.mpr fun ε hε s => ?_
  refine ⟨{y | |y| < |s| + 1},continuous_abs.continuousAt
    (gt_mem_nhds (show |s| < |s|+1 by linarith)),?_⟩
  have h₁ := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul 4
  have h₂ : Tendsto (fun d : ℕ => (d:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f := fun d : ℕ => (d:ℝ)) (fun _ => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  have hs := (h₁.mul_const (Real.exp (8*(|s|+1)))).add (tendsto_const_nhds (x := D) |>.div_atTop h₂)
  simp only [mul_zero,zero_mul,add_zero] at hs
  obtain ⟨d,hd'⟩ := (hs.eventually (gt_mem_nhds (show 0 < ε/2 by positivity))).exists
  filter_upwards [eventually_ge_atTop (box (3*d+3))] with Λ hΛ t ht
  have he (Γ : Finset ℤ) (h : box (3*d+3) ⊆ Γ) :
      |Thermal.finite Γ W ω β t - Thermal.finite (box (3*d+3)) W ω β t| < ε/2 := by
    refine (hd hω le_rfl h t).trans_lt (lt_of_le_of_lt ?_ hd')
    change |t| < |s|+1 at ht
    gcongr
  have hl : |thermalCorr W ω β t - Thermal.finite (box (3*d+3)) W ω β t| ≤ ε/2 :=
    le_of_tendsto ((Thermal.finite_tendsto W β hB hω t).sub_const _).abs
      ((eventually_ge_atTop _).mono fun Γ h => (he Γ h).le)
  rw [Real.dist_eq]
  exact (abs_sub_le _ (Thermal.finite (box (3*d+3)) W ω β t) _).trans_lt
    (by rw [abs_sub_comm _ (Thermal.finite Λ W ω β t)]; linarith [he Λ hΛ])

theorem thermalCorr_continuous : Continuous (thermalCorr W ω β) :=
  (thermalCorr_uniform W β hB hω).continuous
    (Eventually.of_forall fun Λ => Thermal.continuous_correlation
      (H_selfAdjoint Λ W ω) (Z_selfAdjoint _ _) β).frequently

theorem thermal_memory_integrable (T : ℝ) :
    IntervalIntegrable (fun t => 2 * (T-t)/T^2 * thermalCorr W ω β t) volume 0 T :=
  ((show Continuous (fun t : ℝ => 2 * (T-t)/T^2) by fun_prop).mul
    (thermalCorr_continuous W β hB hω)).intervalIntegrable _ _

theorem thermal_memory_limit (T : ℝ) :
    Tendsto (fun Λ => triangular (Thermal.finite Λ W ω β) T) atTop
      (𝓝 (triangular (thermalCorr W ω β) T)) :=
  Thermal.triangular_tendsto (Λ := id) (Thermal.finite_tendsto W β hB hω) T

theorem thermal_memory_unit {T : ℝ} (hT : 0 < T) :
    triangular (thermalCorr W ω β) T ∈ Set.Icc (0:ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (thermal_memory_limit W β hB hω T)
    (Eventually.of_forall fun Λ => Thermal.finite_in_unit W β Λ ω hT)

end Mbl.Heisenberg
