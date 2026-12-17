import Kpz.ThermalCorrected.ApproximateCut

/-!
# The uniform upper arc from approximate finite waves

A different observation space may be used for each duration and
momentum. The error in the transport equation need only decay
inversely with the duration. No infinite-volume auxiliary dynamics
are required.
-/

noncomputable section

open MeasureTheory Filter Set Kpz.ThermalCurrent
open scoped Topology InnerProductSpace ENNReal

namespace Kpz.ThermalTransport

open timeSum
variable {X : Spectrum}

/-- Bounds on the transported spin and the remaining current at one
finite wave length for each sufficiently large observation time. -/
def FiniteErasure (X : Spectrum) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∀ᶠ T : ℝ in atTop, ∀ k : ℝ,
    ∃ (F : Realization (X.I k)) (R : Probe F T D) (W : Transported R),
      ‖W.b‖ ≤ D*T^(2/3+ε) ∧ ‖W.z‖ ≤ D*T^(-1/3+ε)

theorem mass_of_projection {k w : ℝ} (F : Realization (X.I k)) :
    X.currentMass k w = ‖F.P (Icc (-w) w) F.x‖^2 := by
  rw [Spectrum.currentMass,← F.spectral.sm_real F.x measurableSet_Icc,F.measure]

theorem FiniteErasure.upper (h : FiniteErasure X) : UpperArc X.currentMass := by
  intro δ hδ
  let ε := δ/2
  let p := -(1:ℝ)/3+ε
  obtain ⟨D,hD,ht⟩ := h ε (by unfold ε; positivity)
  have he : ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ k : ℝ,
      X.currentMass k w ≤ (10*D*((2:ℝ)⁻¹)^p)^2*w^(2/3-δ) := by
    have hd : Tendsto (fun w : ℝ => (2*w)⁻¹) (𝓝[>] 0) atTop :=
      (tendsto_inv_nhdsGT_zero.comp
        ((show Tendsto (fun w : ℝ => 2*w) (𝓝[>] 0) (𝓝[>] 0) from by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
          · simpa using (show Tendsto (fun w : ℝ => 2*w) (𝓝[>] (0:ℝ)) (𝓝 (2*0)) from
              ((continuousAt_id (x:=(0:ℝ))).const_mul (2:ℝ)).continuousWithinAt)
          filter_upwards [self_mem_nhdsWithin] with w hw
          exact (mul_pos (by norm_num : (0:ℝ)<2) (show 0 < w from hw)))))
    filter_upwards [hd.eventually ht,hd.eventually (eventually_ge_atTop (1:ℝ)),
      self_mem_nhdsWithin] with w hw hT₁ hw₀
    have hw₁ : 0 < w := hw₀
    intro k
    let T := (2*w)⁻¹
    have hT : 0 < T := by unfold T; positivity
    obtain ⟨F,R,W,hb,hz⟩ := hw k
    have htw : T*w ≤ 1/2 := by unfold T; field_simp; norm_num
    have hg := W.projection hD.le hT hw₁.le htw
    have ho := (norm_le R.group hT.le W.z).trans (mul_le_mul_of_nonneg_left hz hT.le)
    have hu : 1 ≤ T^(2/3+ε) := Real.one_le_rpow hT₁ (by unfold ε; positivity)
    have ha : T*(D*T^(-1/3+ε)) = D*T^(2/3+ε) := by
      rw [mul_left_comm,mul_comm T,← Real.rpow_add_one hT.ne',
        show -1/3+ε+1=2/3+ε by ring]
    have hs : ‖F.P (Icc (-w) w) F.x‖ ≤ 10*D*T^p := by
      apply le_of_mul_le_mul_left _ hT
      rw [mul_assoc (10:ℝ),mul_left_comm T,show p = -1/3+ε by rfl,ha]
      exact hg.trans (by linarith [mul_le_mul_of_nonneg_left hu hD.le])
    rw [mass_of_projection F]
    refine (pow_le_pow_left₀ (norm_nonneg _) hs 2).trans_eq ?_
    rw [show T = (2:ℝ)⁻¹*w⁻¹ by unfold T; rw [mul_inv],
      Real.mul_rpow (by norm_num) (by positivity),← mul_assoc,mul_pow,Real.inv_rpow hw₁.le,
      ← Real.rpow_neg hw₁.le,← Real.rpow_two (w^(-p)),← Real.rpow_mul hw₁.le]
    congr 2
    unfold p ε
    ring
  obtain ⟨w,hw,hu⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp he
  exact ⟨_,w,by positivity,hw,fun k u hu₀ hu₁ => hu ⟨hu₀,hu₁⟩ k⟩

end Kpz.ThermalTransport
