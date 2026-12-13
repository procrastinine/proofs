module

public import Quench.Protocol.Barrier

/-!
# Crossing between real and imaginary durations

For the inward implication the real data tend uniformly to zero
on a short interval. For the outward implication the analytic
family can depend on the requested accuracy. This accommodates
a small change in the initial Gibbs state, with a strip width
that may itself shrink to zero.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

variable {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {A : ι → ℂ}
    {r s K : ℝ}

theorem barrier_small {ε : ℝ} (hε : 0 < ε) (K : ℝ) (hr : 0 < r) :
    ∃ N : ℝ, 0 ≤ N ∧ K * Real.exp (-(N*r^2)) < ε := by
  have ht := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.atTop_mul_const (sq_pos_of_pos hr))).const_mul K
  rw [mul_zero] at ht
  exact ((eventually_ge_atTop 0).and (ht.eventually (gt_mem_nhds hε))).exists

theorem barrier_inward (hd : ∀ i, Differentiable ℂ (F i)) (hK : 0 ≤ K)
    (hb : ∀ᶠ i in l, ∀ z ∈ halfDisk r, ‖F i z‖ ≤ K)
    (ht : ∀ δ > 0, ∀ᶠ i in l, ∀ x : ℝ, |x| ≤ r → ‖F i x‖ ≤ δ)
    (hs : s ∈ Ioo 0 r) : Tendsto (fun i => F i (down s)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N,hN,hc⟩ := barrier_small (half_pos hε) K (sub_pos.mpr hs.2)
  let E := Real.exp (N*(2*r*s-s^2))
  have he : 0 < E := Real.exp_pos _
  have hp : 0 < ε/2/E := by positivity
  filter_upwards [hb,ht _ hp] with i hi hh
  rw [dist_zero_right]
  refine (barrier_bound (hd i) hK hp.le hi hh hN (Ioo_subset_Icc_self hs)).trans_lt ?_
  rw [div_mul_cancel₀ _ he.ne']
  linarith

def BoundaryApproximation (l : Filter ι) (A : ι → ℂ) : Prop :=
  ∀ δ > 0, ∃ F : ι → ℂ → ℂ, ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧
    (∀ i, Differentiable ℂ (F i)) ∧
    (∀ᶠ i in l, ∀ z ∈ halfDisk r, ‖F i z‖ ≤ K) ∧
    (∀ᶠ i in l, ∀ x : ℝ, |x| ≤ r → ‖F i x - A i‖ ≤ δ) ∧
    ∀ s ∈ Ioo 0 r, Tendsto (fun i => F i (down s)) l (𝓝 0)

theorem BoundaryApproximation.tendsto (h : BoundaryApproximation l A) :
    Tendsto A l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε/4
  have hδ : 0 < δ := by unfold δ;positivity
  obtain ⟨F,r,K,hr,hK,hd,hb,he,ht⟩ := h δ hδ
  let B := K+(δ+K)
  have hB : 0 ≤ B := by unfold B;positivity
  obtain ⟨N,hN,hc⟩ := barrier_small hδ B hr
  let bound (s : ℝ) :=
    δ * Real.exp (N*(2*r*s-s^2)) + B * Real.exp (-(N*(r-s)^2))
  have ha : bound 0 < 3*δ := by
    simp only [bound,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,Real.exp_zero,mul_one]
    linarith
  have hu := (show Continuous bound by unfold bound;fun_prop).tendsto 0
  obtain ⟨s,hs,hs'⟩ := ((eventually_mem_nhdsWithin.and
    ((hu.eventually (gt_mem_nhds ha)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))).and
      ((gt_mem_nhds hr : ∀ᶠ s in 𝓝 (0:ℝ), s < r).filter_mono nhdsWithin_le_nhds)).exists
  have hs₀ : s ∈ Ioo 0 r := ⟨hs.1,hs'⟩
  filter_upwards [hb,he,Metric.tendsto_nhds.mp (ht s hs₀) δ hδ] with i hi hi' hg
  rw [dist_zero_right] at hg ⊢
  have h₀ : ‖A i‖ ≤ δ+K := by
    refine (norm_le_norm_sub_add _ (F i 0)).trans (add_le_add ?_ (hi 0 ?_))
    · rw [norm_sub_rev]
      simpa using hi' 0 (by simpa using hr.le)
    · simp [halfDisk_mem,hr.le]
  have h₁ := barrier_bound ((hd i).sub_const (A i)) hB hδ.le
    (fun z hz => (norm_sub_le _ _).trans (add_le_add (hi z hz) h₀)) hi' hN
    (Ioo_subset_Icc_self hs₀)
  change ‖F i (down s) - A i‖ ≤ bound s at h₁
  have h₂ := norm_le_norm_sub_add (A i) (F i (down s))
  rw [norm_sub_rev] at h₂
  linarith [hs.2,show ε = 4*δ by unfold δ;ring]

end Quench.Protocol
end
