import Kpz.Profile.ScatterOpticalInterval
import Kpz.Profile.ScatterOpticalWave
import Kpz.Profile.ScatterOpticalModulus

/-!
# The low-frequency current coefficient

At zero momentum, the strong profile alone fixes the optical
coefficient with a power remainder. The profile modulus gives
uniformity in the region where momentum is at most the critical
frequency scale to the power two thirds.
-/

noncomputable section
open Matrix Filter Set MeasureTheory
open scoped Topology ENNReal

namespace Kpz.Profile
open Kpz.Setting Kpz.Rows Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum Optical

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} {G : ℝ → ℝ}

lemma CurrentUpper.rescaled {C : ℝ} (h : CurrentUpper q C) (k : ℝ) {v : ℝ} (hv : 0 < v) :
    (Optical.rescaled (Ik q k) v).real (Icc (-1) 1) ≤ C := by
  rw [rescaled_interval hv,one_mul,show (-2/3:ℝ) = -(2/3:ℝ) by ring,Real.rpow_neg hv.le,
    ←div_eq_inv_mul,div_le_iff₀ (by positivity)]
  exact h k v hv

namespace Optical

lemma bound_interval {k v a B C : ℝ} (hv : 0 < v) (ha : 0 < a)
    (hg : 0 < G 0) (hu : CurrentUpper q C) (hb : 0 ≤ B)
    (he : ∀ t, |(∫ x, kernT t x ∂rescaled (Ik q k) v) - 2*G 0*|t|^(4/3:ℝ)| ≤
        B*a^16*(1+t^2)) :
    |v^(-2/3:ℝ)*(Ik q k).real (Icc (-v) v) - 3*coefficient G| ≤
      (2*C + 6*coefficient G + 2*tentConstant*(4*G 0 + 3*B))*a := by
  simpa only [rescaled_interval hv,one_mul] using
    unit_interval ha hg (hu.rescaled k hv) hb he

private lemma sixteenth {x : ℝ} (hx : 0 ≤ x) (δ : ℝ) :
    (x^(δ/16))^16 = x^δ := by
  rw [← Real.rpow_mul_natCast hx]
  congr 1
  push_cast
  ring

end Optical

namespace StrongLimit

/-- The optical singularity at exactly zero momentum has a power
remainder, with no additional smoothness condition on the profile. -/
theorem optical_zero_rate (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ v : ℝ, 0 < v →
      |v^(-2/3:ℝ)*(Ik q 0).real (Icc (-v) v) - 3*coefficient G| ≤ C*v^η := by
  obtain ⟨δ,B,hδ,hδ',hB,hb⟩ := h.optical_transform hd hH h0 ht
  obtain ⟨A,_,_,hA,_,_,hu,_⟩ := h.sharp_current hd hH h0 ht
  have hg := h.zero_pos hd hH h0 ht
  have hD := coefficient_pos hg
  have hT := tentConstant_pos
  refine ⟨2*A+6*coefficient G+2*tentConstant*(4*G 0+3*B),δ/16,by positivity,by positivity,
    fun v hv => bound_interval hv (by positivity) hg hu hB.le (fun t => ?_)⟩
  have he := hb 0 v hv (by simp [Real.pi_pos.le]) t
  rw [zero_div,zero_mul,mul_right_comm (2:ℝ) _ (G 0)] at he
  rw [sixteenth hv.le]
  exact he.trans (mul_le_mul_of_nonneg_left
    (rpow_quadratic (by linarith) (by linarith) _) (by positivity))

/-- The leading optical coefficient is strictly positive. -/
theorem optical_zero (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) :
    0 < coefficient G ∧ Tendsto (fun v : ℝ => v^(-2/3:ℝ)*(Ik q 0).real (Icc (-v) v))
      (𝓝[>] 0) (𝓝 (3 * coefficient G)) := by
  obtain ⟨C,η,hC,hη,he⟩ := h.optical_zero_rate hd hH h0 ht
  refine ⟨coefficient_pos (h.zero_pos hd hH h0 ht),tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (g := fun v : ℝ => C*v^η) ?_
  · filter_upwards [self_mem_nhdsWithin] with v hv
    rw [Real.norm_eq_abs]
    exact he v hv
  have hpow : Tendsto (fun v : ℝ => v^η) (𝓝[>] 0) (𝓝 (0^η)) :=
    (Real.continuous_rpow_const (by exact hη.le)).continuousWithinAt
  simpa [Real.zero_rpow hη.ne'] using hpow.const_mul C

/-- Uniform comparison with the optical coefficient throughout the
small-momentum part of the frequency window. -/
theorem optical_interval (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0)
    (hm : ∃ L : ℝ, 0 < L ∧ ∀ p y : ℝ, |p-y| ≤ 1 →
      |G p-G y| ≤ L*|p-y| * (1+Real.log |p-y|⁻¹)^11) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ k v : ℝ, 0 < v → v ≤ 1 → |k| ≤ v^(2/3:ℝ) →
      |v^(-2/3:ℝ)*(Ik q k).real (Icc (-v) v) - 3*coefficient G| ≤
        C*(v^η + (|k| / v^(2/3:ℝ))^η) := by
  obtain ⟨δ,B,hδ,hδ',hB,hb⟩ := h.optical_transform hd hH h0 ht
  obtain ⟨A,_,_,hA,_,_,hu,_⟩ := h.sharp_current hd hH h0 ht
  obtain ⟨L,hL,hl⟩ := h.holder hd hH h0 ht hm hδ (by linarith)
  have hg := h.zero_pos hd hH h0 ht
  have hD := coefficient_pos hg
  have hT := tentConstant_pos
  refine ⟨2*A+6*coefficient G+2*tentConstant*(4*G 0+3*(B+2*L)),δ/16,
    by positivity,by positivity,fun k v hv hv1 hk => ?_⟩
  let a := v^(δ/16) + (|k|/v^(2/3:ℝ))^(δ/16)
  have ha : 0 < a := by unfold a; positivity
  have hp : |k| ≤ Real.pi := hk.trans ((Real.rpow_le_one hv.le hv1 (by norm_num)).trans
    (by linarith [Real.pi_gt_three]))
  have hva : v^δ ≤ a^16 := by
    rw [←sixteenth hv.le]
    exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by positivity)) 16
  have hka : (|k|/v^(2/3:ℝ))^δ ≤ a^16 := by
    rw [←sixteenth (by positivity : 0 ≤ |k|/v^(2/3:ℝ))]
    exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left (by positivity)) 16
  refine bound_interval hv ha hg hu (by positivity : 0 ≤ B+2*L) (fun t => ?_)
  have he := (hb k v hv hp t).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hva hB.le)
      (rpow_quadratic (by linarith) (by linarith) t) (by positivity) (by positivity))
  have hy := holder_time hL.le hδ.le (by linarith) hl (k/v^(2/3:ℝ)) 0 t
  rw [zero_mul,sub_zero,abs_div,abs_of_nonneg (Real.rpow_nonneg hv.le _),
    mul_right_comm (2:ℝ) _ (G 0)] at hy
  have hz := hy.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hka
    (by positivity : 0 ≤ 2*L)) (by positivity))
  exact (abs_sub_le _ _ _).trans ((add_le_add he hz).trans_eq (by ring))

end StrongLimit
end Kpz.Profile
