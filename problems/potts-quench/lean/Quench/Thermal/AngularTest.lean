module

public import Quench.Thermal.TransferWeight

/-!
# Angular packets and spatial damping

At positive real separation a spatial heat factor makes the original
transfer integral absolutely convergent. Integration in the two null
coordinates gives the product of the two packet transforms including
the phase of the centered angular interval.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped Real

namespace Quench.Thermal

open Complex Quench.Tower

def angularProbe (f g : ℝ → ℝ) (q : Lab) := f q.1 * g q.2

def dampedPair (τ : Measure Transfer) (r : ℝ) (f g : ℝ → ℝ) :=
  ∫ q, centerIm τ r q * angularProbe f g q

variable {τ : Measure Transfer} {b r : ℝ} {f g : ℝ → ℝ}

theorem angularProbe_integrable (hf : Interior f) (hg : Interior g) :
    Integrable (angularProbe f g) volume :=
  (hf.smooth.continuous.integrable_of_hasCompactSupport hf.compact).mul_prod
    (hg.smooth.continuous.integrable_of_hasCompactSupport hg.compact)

theorem angularProbe_radius (hf : Interior f) (hg : Interior g) :
    ∃ a ∈ Ioo 0 π, ∀ q, angularProbe f g q ≠ 0 → |q.1| ≤ a ∧ |q.2| ≤ a := by
  let S := insert 0 (tsupport f ∪ tsupport g)
  have hS : IsCompact S := (hf.compact.union hg.compact).insert _
  obtain ⟨u,hu,hm⟩ := hS.exists_isMaxOn (insert_nonempty _ _) continuous_abs.continuousOn
  have hp : |u| < π := by
    rw [abs_lt]
    rcases hu with rfl|hu|hu
    · exact ⟨neg_lt_zero.mpr Real.pi_pos,Real.pi_pos⟩
    · exact hf.inside hu
    · exact hg.inside hu
  obtain ⟨a,ha,hd⟩ := exists_between hp
  refine ⟨a,⟨(abs_nonneg _).trans_lt ha,hd⟩,fun q hq => ?_⟩
  have ht := mul_ne_zero_iff.mp hq
  exact ⟨(hm (show q.1 ∈ S from Or.inr (Or.inl (subset_tsupport f ht.1)))).trans ha.le,
    (hm (show q.2 ∈ S from Or.inr (Or.inr (subset_tsupport g ht.2)))).trans ha.le⟩

theorem centerWave_factor (r : ℝ) (p : Transfer) (q : Lab) :
    centerWave r q p = wave p.2 π * (wave (firstWave p) q.1 * wave (secondWave p) q.2)
      * (transferHeat r p:ℂ) := by
  unfold centerWave transferWave translate centerTime centerAngle firstWave secondWave wave
    transferHeat decay
  rw [ofReal_exp,← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem centerWave_integral (r : ℝ) (p : Transfer) (f g : ℝ → ℝ) :
    (∫ q, centerWave r q p * (angularProbe f g q:ℂ)) =
      centerPacket f g p * (transferHeat r p:ℂ) := by
  have he (q : Lab) : centerWave r q p * (angularProbe f g q:ℂ) =
      wave p.2 π * ((wave (firstWave p) q.1 * (f q.1:ℂ)) *
        (wave (secondWave p) q.2 * (g q.2:ℂ))) * (transferHeat r p:ℂ) := by
    rw [centerWave_factor,angularProbe,ofReal_mul]
    ring
  simp only [he,integral_mul_const,integral_const_mul]
  rw [centerPacket,packet,packet,← integral_prod_mul]
  rfl

theorem TransferGrowth.test_integrable (h : TransferGrowth τ b) (hr : 0 < r)
    (hf : Interior f) (hg : Interior g) :
    Integrable (Function.uncurry (fun p q => centerWave r q p * (angularProbe f g q:ℂ)))
      (τ.prod volume) := by
  refine ((h.integrable _ hr).mul_prod (angularProbe_integrable hf hg).norm).mono'
    ?_ (ae_of_all _ fun v => ?_)
  · have h₁ := hf.smooth.continuous
    have h₂ := hg.smooth.continuous
    apply Measurable.aestronglyMeasurable
    unfold Function.uncurry centerWave transferWave translate centerTime centerAngle angularProbe
    fun_prop
  simp only [Function.uncurry,norm_mul,norm_real,centerWave_norm]
  exact le_rfl

theorem TransferGrowth.damped (h : TransferGrowth τ b) (hr : 0 < r)
    (hf : Interior f) (hg : Interior g) :
    dampedPair τ r f g = ∫ p, (centerPacket f g p).im * transferHeat r p ∂τ := by
  have : SFinite τ := h.sFinite
  have hi := h.test_integrable hr hf hg
  have he := integral_integral_swap hi
  have hj := hi.integral_prod_left
  have hk := hi.integral_prod_right
  simp only [Function.uncurry,centerWave_integral] at hj
  simp only [Function.uncurry,integral_mul_const] at hk
  simp only [centerWave_integral,integral_mul_const] at he
  have h₁ := integral_im hj
  have h₂ := integral_im hk
  simp only [RCLike.im_to_complex,im_mul_ofReal] at h₁ h₂
  exact h₂.trans ((congrArg Complex.im he.symm).trans h₁.symm)

end Quench.Thermal
end
