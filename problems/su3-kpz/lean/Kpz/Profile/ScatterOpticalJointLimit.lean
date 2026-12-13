import Kpz.Profile.ScatterOpticalScaling

/-!
# Joint limit of the current spectrum

For a continuous compactly supported test and any converging rescaled
momentum, the limit is the optical density at zero and the weighted
frequency law elsewhere. For a Lipschitz test the error relative to
the actual rescaled momentum has a power rate throughout the zone.
-/
noncomputable section
open Matrix Filter Set MeasureTheory
open scoped Topology ENNReal

namespace Kpz.Profile
open Kpz.Setting Kpz.Rows Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum Optical

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {P : ProbabilityMeasure ℝ} {f : ℝ → ℝ}

namespace Optical

lemma power_small {ι : Type*} {l : Filter ι} {v : ι → ℝ}
    (hv : Tendsto v l (𝓝[>] 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun i => (v i)^δ) l (𝓝 0) := by
  have hc : Continuous (fun x : ℝ => x^δ) := Real.continuous_rpow_const hδ.le
  simpa [Function.comp_def,Real.zero_rpow hδ.ne'] using
    (hc.tendsto 0).comp (tendsto_nhds_of_tendsto_nhdsWithin hv)

lemma eventually_small {ι : Type*} {l : Filter ι} {v : ι → ℝ}
    (hv : Tendsto v l (𝓝[>] 0)) : ∀ᶠ i in l, 0 < v i ∧ v i ≤ 1 :=
  (hv.eventually self_mem_nhdsWithin).and
    ((tendsto_nhds_of_tendsto_nhdsWithin hv).eventually_le_const zero_lt_one)

lemma momentum_small {ι : Type*} {l : Filter ι} {v k : ι → ℝ} {κ : ℝ}
    (hv : Tendsto v l (𝓝[>] 0))
    (hk : Tendsto (fun i => k i/(v i)^(2/3:ℝ)) l (𝓝 κ)) : Tendsto k l (𝓝 0) := by
  have ht := hk.mul (power_small hv (by norm_num : (0:ℝ)<2/3))
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_small hv] with i hi
  exact div_mul_cancel₀ _ (by have := hi.1; positivity)

end Optical

namespace StrongLimit

theorem joint_lipschitz_rate (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) (hp : FrequencyLaw G P) :
    ∃ η : ℝ, 0 < η ∧ ∀ {f : ℝ → ℝ}, Continuous f → HasCompactSupport f →
      ∀ {L : ℝ}, 0 ≤ L → (∀ x y, |f x-f y| ≤ L*|x-y|) →
      ∃ C : ℝ, 0 < C ∧ ∀ k v : ℝ, 0 < v → v ≤ 1 → |k| ≤ Real.pi →
        |v^(-2/3:ℝ)*(∫ w, f (w/v) ∂Ik q k) -
          ∫ y, f y ∂joint G P (k/v^(2/3:ℝ))| ≤ C*v^η := by
  obtain ⟨B,D,δ,hB,hD,hδ,hj,hc⟩ := h.joint_comparison hd hH h0 ht hp
  refine ⟨δ/20,by positivity,?_⟩
  intro f hf hk L hL hl
  obtain ⟨C,hC,he⟩ := test_power hf hk hL hl hB.le hD.le δ hδ
  refine ⟨C,hC,fun k v hv hv' hk' => ?_⟩
  rw [← rescaled_integral hv f hf.measurable]
  exact he (hc k v hv hv' hk').1 (hj _) hv hv' (hc k v hv hv' hk').2

theorem joint_rate (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) (hp : FrequencyLaw G P) :
    ∃ η : ℝ, 0 < η ∧ ∀ {f : ℝ → ℝ}, ContDiff ℝ 1 f → HasCompactSupport f →
      ∃ C : ℝ, 0 < C ∧ ∀ k v : ℝ, 0 < v → v ≤ 1 → |k| ≤ Real.pi →
        |v^(-2/3:ℝ)*(∫ w, f (w/v) ∂Ik q k) -
          ∫ y, f y ∂joint G P (k/v^(2/3:ℝ))| ≤ C*v^η := by
  obtain ⟨η,hη,he⟩ := h.joint_lipschitz_rate hd hH h0 ht hp
  refine ⟨η,hη,?_⟩
  intro f hf hk
  obtain ⟨L,hL,hl⟩ := smooth_lipschitz hf hk
  exact he hf.continuous hk hL.le hl

/-- Joint convergence for any approach to the scaling point,
without a regularity hypothesis on the profile beyond its strong limit. -/
theorem joint_limit (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) (hp : FrequencyLaw G P)
    {ι : Type*} {l : Filter ι} {v k : ι → ℝ} {κ : ℝ}
    (hv : Tendsto v l (𝓝[>] 0))
    (hk : Tendsto (fun i => k i/(v i)^(2/3:ℝ)) l (𝓝 κ))
    (hf : Continuous f) (hs : HasCompactSupport f) :
    Tendsto (fun i => (v i)^(-2/3:ℝ)*(∫ w, f (w/v i) ∂Ik q (k i))) l
      (𝓝 (∫ y, f y ∂joint G P κ)) := by
  obtain ⟨B,D,δ,hB,hD,hδ,hj,hc⟩ := h.joint_comparison hd hH h0 ht hp
  obtain ⟨A,hA,ha⟩ := h.bounded hd hH h0 ht
  have hk' := (momentum_small hv hk).abs
  rw [abs_zero] at hk'
  have hu : ∀ᶠ i in l, TransformBound (rescaled (Ik q (k i)) (v i)) B ∧
      TransformError (rescaled (Ik q (k i)) (v i))
        (joint G P (k i/(v i)^(2/3:ℝ))) (D*(v i)^δ) := by
    filter_upwards [eventually_small hv,hk'.eventually_le_const Real.pi_pos] with i hi hi'
    exact hc _ _ hi.1 hi.2 hi'
  have hE : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l,
      TransformError (rescaled (Ik q (k i)) (v i)) (joint G P κ) ε := by
    intro ε hε
    have ht' := joint_continuous hp (h.even hd hH h0 ht) (h.zero_pos hd hH h0 ht) ha h.nonneg
      h.continuous κ (half_pos hε)
    have hh := (power_small hv hδ).const_mul D
    rw [mul_zero] at hh
    filter_upwards [hu,hk.eventually ht',hh.eventually_le_const (half_pos hε)] with i hi hi' hi''
    exact (hi.2.trans hi').mono (by linarith)
  have hlim := compare_tendsto (μ := fun i => rescaled (Ik q (k i)) (v i))
    (ν := fun _ => joint G P κ) hf hs hB.le (hu.mono fun _ hi => hi.1)
    (Eventually.of_forall fun _ => hj κ) hE
  refine (tendsto_sub_nhds_zero_iff.mp hlim).congr' ?_
  filter_upwards [eventually_small hv] with i hi
  exact rescaled_integral hi.1 f hf.measurable

end StrongLimit
end Kpz.Profile
