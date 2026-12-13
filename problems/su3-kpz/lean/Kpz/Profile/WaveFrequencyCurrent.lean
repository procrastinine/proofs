import Kpz.Profile.WaveFrequencyLaw
import Kpz.Profile.WaveFrequencyWindow
import Kpz.LaxChain.Spreading

/-!
# The Ward identity on the frequency scale

The truncated second moment of the rescaled charge law is exactly
the mass of a current interval multiplied by a lattice correction.
This correction tends to one for small nonzero momentum.
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Kpz.Profile

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ ν : ProbabilityMeasure ℝ}

namespace Frequency

variable {k R : ℝ}

lemma ratio_limit : Tendsto (fun k => Dk k^2/|k|^2) (𝓝[≠] 0) (𝓝 1) := by
  have ht : Tendsto (fun k : ℝ => k/2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((show Continuous (fun k : ℝ => k/2) by fun_prop).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    filter_upwards [self_mem_nhdsWithin] with k hk
    exact div_ne_zero hk two_ne_zero
  have h := ((tendsto_sin_div_nhdsNE_zero.comp ht).abs).pow 2
  rw [abs_one,one_pow] at h
  refine h.congr' (.of_forall fun y => ?_)
  simp only [Function.comp_def,abs_div,abs_mul,abs_two,Dk,← div_pow,div_div_eq_mul_div]
  rw [mul_comm _ 2]

lemma scale_pow {k : ℝ} : (|k|^(3/2:ℝ))^(2/3:ℝ) = |k| := by
  rw [← Real.rpow_mul (abs_nonneg _)]
  norm_num

lemma scale_sq {k : ℝ} : (|k|^(3/2:ℝ))^2 = |k|^3 := by
  rw [← Real.rpow_mul_natCast (abs_nonneg _)]
  norm_num

lemma rescaled_second (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    (hk : k ≠ 0) (R : ℝ) :
    let v := R*|k|^(3/2:ℝ)
    second (rescaledFrequency hH h0 ht k) R =
      (Dk k^2/|k|^3)*(Ik q k).real (Icc (-v) v) := by
  intro v
  let s := |k|^(3/2:ℝ)
  have hs : 0 < s := Real.rpow_pos_of_pos (abs_pos.mpr hk) _
  have he : (s⁻¹ * ·) ⁻¹' Icc (-R) R = Icc (-v) v := by
    ext x
    simp only [mem_preimage,mem_Icc,inv_mul_eq_div,le_div_iff₀ hs,div_le_iff₀ hs,neg_mul]
    rfl
  have := (swapBond d).Sk_prob hH h0 ht k
  change (∫ y in Icc (-R) R, y^2 ∂(Sk q k).map (s⁻¹ * ·)) = _
  rw [setIntegral_map measurableSet_Icc (by fun_prop) (by fun_prop),he]
  simp_rw [mul_pow,inv_pow,integral_const_mul, Kpz.setIntegral_sq_of_ward (Sk_ward hH h0 ht k)
    (Icc (-v) v) measurableSet_Icc]
  rw [show s^2 = |k|^3 from scale_sq,measureReal_def]
  ring

theorem current_moment (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    (hk : k ≠ 0) (hR : 0 < R) :
    let v := R*|k|^(3/2:ℝ)
    second (rescaledFrequency hH h0 ht k) R =
      (Dk k^2/|k|^2)*R^(2/3:ℝ) * (v^(-2/3:ℝ)*(Ik q k).real (Icc (-v) v)) := by
  intro v
  have ha : 0 < |k| := abs_pos.mpr hk
  have hv : 0 < v := by unfold v; positivity
  have he : v^(2/3:ℝ) = R^(2/3:ℝ)*|k| := by
    unfold v
    rw [Real.mul_rpow hR.le (by positivity),scale_pow]
  rw [rescaled_second hH h0 ht hk,show (-2/3:ℝ) = -(2/3) by ring,
    Real.rpow_neg hv.le,he]
  have hp : 0 < R^(2/3:ℝ) := by positivity
  unfold v
  field_simp

end Frequency
end Kpz.Profile
