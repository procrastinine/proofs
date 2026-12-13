module

public import Quench.Thermal.Criterion

/-!
# The joint Laplace transform of energy and momentum

A thermal response fixes more than the two separate exponential tails.
At the imaginary spatial argument −ia and angular position π−s, the
continued cylinder gives the transform in every direction (a,s) in
the open diamond. Along any ray the formula diverges at its boundary.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped Real

namespace Quench.Thermal

def jointWeight (a s : ℝ) (q : Lab) := Real.exp (a*q.1 + s*q.2)

def jointDenominator (a s : ℝ) := 2 * (Real.cos a + Real.cos s)

variable {ν : Measure Lab} {C : ℝ → ℝ → ℝ} {a s θ x : ℝ} {z : ℂ}

theorem MidpointPair.continuation (h : MidpointPair ν C) (ht : MidpointTails ν)
    (he : Agree C (normalized x)) (hθ : θ ∈ Ioo 0 (2*π)) (hz : |z.im| < width θ) :
    midpoint ν z θ = denominator θ z ^ (↑(-x):ℂ) / intensity x := by
  let d := width θ
  let S := {w : ℂ | -d < w.im} ∩ {w : ℂ | w.im < d}
  have hs : Convex ℝ S := (convex_halfSpace_gt imLm.isLinear (-d)).inter
    (convex_halfSpace_lt imLm.isLinear d)
  have hd : 0 < d := width_pos hθ
  refine analytic_eq_of_real_ray (S := S) (F := fun w => midpoint ν w θ)
    (G := fun w => denominator θ w ^ (↑(-x):ℂ) / intensity x)
    (fun w hw => ?_) (fun w hw => (inverse_strip (-x) hθ (abs_lt.mpr hw)).div_const)
    hs.isPreconnected (by simp [S,hd]) (fun r hr => ?_) (abs_lt.mp hz)
  · have hh : |w.im| < width θ := abs_lt.mpr hw
    exact ht.analytic (u := id) (v := fun _ => θ) analyticAt_id analyticAt_const
      (by change |w.im| + |π-θ| < π;unfold width at hh;linarith)
  · rw [h r hr.ne' θ hθ,he r hr.ne' ⟨hθ.1,hθ.2.le⟩,normalized,cylinder,
      denominator_real,ofReal_div,ofReal_cpow (cylinder_gap hr θ).le]

theorem jointDenominator_pos (hd : |a| + |s| < π) : 0 < jointDenominator a s := by
  have hh := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg a)
    (sub_le_self π (abs_nonneg s)) (show |a| < π - |s| by linarith)
  rw [Real.cos_pi_sub,Real.cos_abs,Real.cos_abs] at hh
  unfold jointDenominator
  linarith

theorem jointDenominator_zero (hd : |a| + |s| = π) : jointDenominator a s = 0 := by
  have hh : Real.cos |a| = Real.cos (π - |s|) := by congr 1;linarith
  rw [Real.cos_abs,Real.cos_pi_sub,Real.cos_abs] at hh
  unfold jointDenominator
  linarith

theorem midpointWave_joint (a s : ℝ) (q : Lab) :
    midpointWave (-(a:ℂ)*I) (↑(π-s):ℂ) q = ↑(jointWeight a s q) := by
  rw [midpointWave,jointWeight,ofReal_exp,ofReal_add,ofReal_mul,ofReal_mul,ofReal_sub]
  congr 1
  ring_nf
  simp [I_sq]

theorem MidpointTails.joint (ht : MidpointTails ν) (hd : |a| + |s| < π) :
    Integrable (jointWeight a s) ν := by
  obtain ⟨b,hb,hb'⟩ := exists_between hd
  have hp : 0 < b := lt_of_le_of_lt (by positivity) hb
  refine (ht.majorant_integrable ⟨hp,hb'⟩).mono' (by unfold jointWeight;fun_prop)
    (ae_of_all _ fun q => ?_)
  rw [← norm_real,← midpointWave_joint]
  exact midpointWave_bound (by simpa using hb.le) q

theorem MidpointPair.joint (h : MidpointPair ν C) (ht : MidpointTails ν)
    (he : Agree C (normalized x)) (hd : |a| + |s| < π) :
    (∫ q, jointWeight a s q ∂ν) = jointDenominator a s ^ (-x) / intensity x := by
  have hθ : π-s ∈ Ioo 0 (2*π) := by
    constructor <;> linarith [le_abs_self s,neg_le_abs s,abs_nonneg a]
  have hz : |(-(a:ℂ)*I).im| < width (π-s) := by
    simp only [neg_mul,neg_im,mul_I_im,ofReal_re,abs_neg,width,sub_sub_cancel]
    linarith
  have hm := h.continuation ht he hθ hz
  have hf : denominator (π-s) (-(a:ℂ)*I) = ↑(jointDenominator a s) := by
    rw [denominator,cosh_mul_I,cos_neg,← ofReal_cos,← ofReal_cos,Real.cos_pi_sub,
      jointDenominator]
    push_cast
    ring
  apply ofReal_injective
  rw [midpoint,hf] at hm
  simp only [midpointWave_joint,integral_complex_ofReal] at hm
  rw [ofReal_div,ofReal_cpow (jointDenominator_pos hd).le]
  exact hm

theorem jointWeight_segment {t : ℝ} (ht : t ∈ Icc 0 1) (a s : ℝ) (q : Lab) :
    jointWeight (t*a) (t*s) q ≤ 1 + jointWeight a s q := by
  rw [jointWeight,jointWeight,mul_assoc,mul_assoc,← mul_add]
  rcases le_total (a*q.1+s*q.2) 0 with h|h
  · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht.1 h)).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)
  · exact (Real.exp_le_exp.mpr (mul_le_of_le_one_left h ht.2)).trans
      (le_add_of_nonneg_left zero_le_one)

theorem MidpointPair.joint_iff (h : MidpointPair ν C) (ht : MidpointTails ν)
    (he : Agree C (normalized x)) (hx : 0 < x) (hx' : x < 1) :
    Integrable (jointWeight a s) ν ↔ |a| + |s| < π := by
  refine ⟨fun hi => ?_,ht.joint⟩
  by_contra! hn
  let d := |a| + |s|
  let u := π/d
  have hd : 0 < d := Real.pi_pos.trans_le hn
  have hu : 0 < u := div_pos Real.pi_pos hd
  have hu' : u ≤ 1 := div_le_one_of_le₀ hn hd.le
  have hb : jointDenominator (u*a) (u*s) = 0 := by
    apply jointDenominator_zero
    rw [abs_mul,abs_mul,abs_of_pos hu,← mul_add]
    exact div_mul_cancel₀ π hd.ne'
  have _ := ht.2.finite
  have hm := (integrable_const (1:ℝ)).add hi
  let M := ∫ q, 1 + jointWeight a s q ∂ν
  let L := fun t => M * intensity x * jointDenominator (t*a) (t*s) ^ x
  have hc : Continuous L := by
    unfold L jointDenominator
    fun_prop (disch := positivity)
  have hl : Tendsto L (𝓝[<] u) (𝓝 0) := by
    have hu₀ : L u = 0 := by simp only [L,hb,Real.zero_rpow hx.ne',mul_zero]
    exact hu₀ ▸ tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto u)
  refine (not_le.mpr zero_lt_one) (ge_of_tendsto hl ?_)
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (lt_mem_nhds hu)] with t htu ht₀
  change t < u at htu
  have htd : |t*a| + |t*s| < π := by
    rw [abs_mul,abs_mul,abs_of_pos ht₀,← mul_add]
    exact (lt_div_iff₀ hd).mp htu
  have hm' : (∫ q, jointWeight (t*a) (t*s) q ∂ν) ≤ M :=
    integral_mono (ht.joint htd) hm (fun q => jointWeight_segment ⟨ht₀.le,htu.le.trans hu'⟩ _ _ q)
  have hp := intensity_pos hx hx'
  have hq := Real.rpow_pos_of_pos (jointDenominator_pos htd) x
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hm' hp.le) hq.le)
  rw [h.joint ht he htd,Real.rpow_neg (jointDenominator_pos htd).le,
    div_mul_cancel₀ _ hp.ne',inv_mul_cancel₀ hq.ne']

theorem CylinderSpectrum.joint_domain {ρ : Measure Transfer} {b : ℝ}
    {σ : ℕ → ℝ → FiniteMeasure ℝ} (h : CylinderSpectrum ρ ν C b)
    (hl : CylinderLimit σ C) (hr : ThermalLimit σ (profile x)) (hx : 0 < x) (hx' : x < 1) :
    (Integrable (jointWeight a s) ν ↔ |a| + |s| < π) ∧
    (|a| + |s| < π →
      (∫ q, jointWeight a s q ∂ν) = jointDenominator a s ^ (-x) / intensity x) := by
  have he := (hl.thermal_iff h.regular hx hx').mp hr
  have ht : MidpointTails ν := ⟨h.midpoint.momentum hx h.energy he,h.energy⟩
  exact ⟨h.midpoint.joint_iff ht he hx hx',h.midpoint.joint ht he⟩

end Quench.Thermal
end
