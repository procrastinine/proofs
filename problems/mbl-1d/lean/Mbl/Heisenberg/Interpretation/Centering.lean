module

public import Mbl.Heisenberg.Interpretation.ThermalLimits

/-!
# Centering in the infinite Gibbs state

The mean of the spin and the real part of its two-time function have
limits separately. Subtracting the square of the limiting mean recovers
the connected correlation used in the theorem.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.LateTime MeasureTheory Filter
open scoped Topology ENNReal Matrix.Norms.L2Operator

open Thermal

variable (W : ℝ) {ω : ℤ → ℝ} (β : ℝ) {B : ℝ}
variable (hB : 0 ≤ B) (hω : ∀ i, |ω i| ≤ B)

def spinMean (W : ℝ) (ω : ℤ → ℝ) (β : ℝ) : ℝ :=
  limUnder atTop (fun Λ => (gibbs (H Λ W ω) β (Z Λ 0)).re)

include hB hω

theorem spinMean_limit :
    Tendsto (fun Λ => (gibbs (H Λ W ω) β (Z Λ 0)).re) atTop (𝓝 (spinMean W ω β)) := by
  obtain ⟨D,_,hd⟩ := endpoint_box W β hB 1
  have ha : Tendsto (fun d : ℕ => (d:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f := fun d : ℕ => (d:ℝ)) (fun _ => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  have hh := (tendsto_const_nhds (x := D)).div_atTop ha
  refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
    (Metric.cauchySeq_iff'.mpr (fun ε hε => ?_)))
  obtain ⟨d,hd'⟩ := (hh.eventually (gt_mem_nhds hε)).exists
  let n := 2*d+3
  refine ⟨box n,fun Γ hΓ => ?_⟩
  have he := hd hΓ hω (show 0+2*d+3 ≤ n by simp [n]) (Z_norm_le _ 0)
    ((Z_supported _ _).mono (singleton_subset_iff.mpr (box_center 0)))
  rw [embed_Z hΓ (box_center n),pow_one] at he
  rw [Real.dist_eq]
  exact he.trans_lt hd'

theorem spinMean_gibbs :
    Tendsto (fun Λ => gibbs (H Λ W ω) β (Z Λ 0)) atTop (𝓝 (spinMean W ω β : ℂ)) := by
  have ht := (Complex.continuous_ofReal.tendsto _).comp (spinMean_limit W β hB hω)
  exact ht.congr fun Γ => gibbs_real (H_selfAdjoint _ _ _) _ (Z_selfAdjoint _ _)

theorem uncentered_limit (t : ℝ) :
    Tendsto (fun Λ => (gibbs (H Λ W ω) β
      (Z Λ 0 * orbit (H Λ W ω) (Z Λ 0) t)).re) atTop
        (𝓝 (thermalCorr W ω β t + spinMean W ω β ^ 2)) := by
  refine ((finite_tendsto W β hB hω t).add ((spinMean_limit W β hB hω).pow 2)).congr fun Γ => ?_
  rw [finite,correlation_expand (H_selfAdjoint _ _ _),sub_add_cancel]

end Mbl.Heisenberg
