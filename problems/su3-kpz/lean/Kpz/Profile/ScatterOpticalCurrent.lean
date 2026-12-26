import Kpz.Profile.CurrentProfile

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

/-- The current spectra of the exchange chain have the profile of the strong limit. -/
theorem current_profile (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) : ∃ δ B : ℝ, CurrentProfile (Ik q) G δ B := by
  obtain ⟨δ,B,h₁,h₂,h₃,h₄⟩ := h.optical_transform hd hH h0 ht
  exact ⟨δ,B,h₁,h₂,h₃,h₄⟩

/-- Comparison with the optical coefficient at every momentum and
frequency. -/
theorem optical_mass (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0)
    (hm : ∃ L : ℝ, 0 < L ∧ ∀ p y : ℝ, |p-y| ≤ 1 →
      |G p-G y| ≤ L*|p-y| * (1+Real.log |p-y|⁻¹)^11) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ η ≤ 1/3 ∧ ∀ k v : ℝ, 0 < v →
      |v^(-2/3:ℝ)*(Ik q k).real (Icc (-v) v) - 3*coefficient G| ≤
        C*(v^η + (|k| / v^(2/3:ℝ))^η) := by
  obtain ⟨δ,B,hp⟩ := h.current_profile hd hH h0 ht
  obtain ⟨A,_,_,hA,_,_,hu,_⟩ := h.sharp_current hd hH h0 ht
  obtain ⟨L,hL,hl⟩ := h.holder hd hH h0 ht hm hp.delta_pos (by linarith [hp.delta_le])
  obtain ⟨C,η,hC,hη,hη',hi⟩ := hp.interval (h.zero_pos hd hH h0 ht) hL.le hl hA
  refine ⟨C,η,hC,hη,hη',fun k => hi k fun v hv => ?_⟩
  have := hu.rescaled k hv
  rwa [rescaled_interval hv,one_mul] at this

/-- Uniform comparison with the optical coefficient throughout the
small-momentum part of the frequency window. -/
theorem optical_interval (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0)
    (hm : ∃ L : ℝ, 0 < L ∧ ∀ p y : ℝ, |p-y| ≤ 1 →
      |G p-G y| ≤ L*|p-y| * (1+Real.log |p-y|⁻¹)^11) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ k v : ℝ, 0 < v → v ≤ 1 → |k| ≤ v^(2/3:ℝ) →
      |v^(-2/3:ℝ)*(Ik q k).real (Icc (-v) v) - 3*coefficient G| ≤
        C*(v^η + (|k| / v^(2/3:ℝ))^η) := by
  obtain ⟨C,η,hC,hη,_,hi⟩ := h.optical_mass hd hH h0 ht hm
  exact ⟨C,η,hC,hη,fun k v hv _ _ => hi k v hv⟩

end StrongLimit
end Kpz.Profile
