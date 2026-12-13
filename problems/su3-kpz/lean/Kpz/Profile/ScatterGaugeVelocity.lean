import Kpz.Profile.ScatterGaugeTransit

/-!
# Translation induced by temporal transport

In a time law the Möbius shear of parameter εs contributes a spatial
shift. In physical units its limit is −4s. The sign comes from the
first variation of the squared width before summing over the heights.
-/
noncomputable section
open Set Filter Topology Real MeasureTheory
open scoped ContDiff
namespace Kpz.Profile.Gauge
open Scatter Scatter.Cell

variable {d : ℕ} [NeZero d] {C : Cutoff} {ε r s v : ℝ}

namespace Shear

variable {h B : ℝ} {p : Place}

theorem moment_limit (C : Cutoff) (d : ℕ) [NeZero d] (hs : |s| ≤ 1) :
    Tendsto (fun ε => moment C d ε s) (𝓝[>] 0) (𝓝 (-4*s*(6/d))) := by
  have hm : ∀ ε : ℝ, Measurable (fun p => baseWeight C d p*incoming ε s p) :=
    fun ε => (base_measurable C d).mul (incoming_measurable ε s)
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ 1/128 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/128))] with ε he hu
    exact ⟨he,le_of_lt hu⟩
  obtain ⟨B,hB,h⟩ := base_bound C d
  have ht : Tendsto (fun ε => ∫ p in upper, baseWeight C d p*incoming ε s p)
      (𝓝[>] 0) (𝓝 (∫ p in upper, baseWeight C d p*(-4*s*p.2))) := by
    refine tendsto_integral_filter_of_dominated_convergence (slabTail B)
      (.of_forall fun ε => (hm ε).aestronglyMeasurable) ?_
      (slab_integrable _).integrableOn ?_
    · filter_upwards [he] with ε hε
      refine .of_forall fun p => h p _ fun hp => ?_
      refine (incoming_bound hε.1 hε.2 hs hp).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      simpa using pow_le_pow_right₀ (show 1 ≤ 1+|p.2| by simp) (by decide : 1 ≤ 3)
    filter_upwards [ae_restrict_mem measurable_upper] with p hp
    exact (incoming_limit s hp).const_mul _
  have hz (p : Place) : baseWeight C d p*(-4*s*p.2) = -4*s*(baseWeight C d p*p.2) := by ring
  simp_rw [hz] at ht
  rw [integral_const_mul,base_moment] at ht
  exact ht.congr' (he.mono fun _ hε => (moment_origin hε.1 hε.2 hs C d).symm)

open Optical

def drift (C : Cutoff) (d : ℕ) (ε s : ℝ) :=
  ∑ a : Fin (d-1), varianceRatio d (height a)*moment C d ε s

theorem drift_limit (C : Cutoff) (hd : 2 ≤ d) (hs : |s| ≤ 1) :
    Tendsto (fun ε => drift C d ε s) (𝓝[>] 0) (𝓝 (-4*s)) := by
  have he (ε : ℝ) : drift C d ε s = (d:ℝ)/6 * moment C d ε s := by
    rw [drift,←Finset.sum_mul,sum_heights hd]
  simp_rw [he]
  have h := (moment_limit C d hs).const_mul ((d:ℝ)/6)
  rw [show (d:ℝ)/6 * (-4*s*(6/d)) = -4*s by field_simp] at h
  exact h

end Shear
end Kpz.Profile.Gauge
