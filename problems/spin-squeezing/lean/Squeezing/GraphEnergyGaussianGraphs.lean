module

public import Squeezing.GraphEnergyGaussianLimits

@[expose] public section

/-!
# Gaussian thermal fluctuations on easy-plane graphs

At fixed positive gap the same conclusion holds for varying temperatures,
including an approach to the transition from the ordered side. The rate
condition then compares the graph cost to the distance from criticality.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open Filter RotationSpectrum
open scoped Topology
variable {n : ℕ → ℕ} {P : ∀ k, Mat (n k)} {b : ℕ → ℝ} {J Jz β c : ℝ}

theorem step_tendsto (hn : Tendsto n atTop atTop) :
    Tendsto (fun k => step (n k)) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn))

theorem rate_tendsto (hn : Tendsto n atTop atTop)
    (hf : Tendsto (fun k => frob (P k) / Real.sqrt (n k)) atTop (𝓝 0)) :
    Tendsto (fun k => step (n k) * rate (P k)) atTop (𝓝 0) := by
  have hs := step_tendsto hn
  have hh := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.comp hn)
  have ht := ((hs.const_mul (1+Real.log 2)).add hf).add hh
  rw [mul_zero,zero_add,add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with k hk
  simp only [rate,step,Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : (n k:ℝ) ≠ 0),
    Function.comp_apply,← Real.sqrt_eq_rpow]
  ring

theorem ordered_side (hn : Tendsto n atTop atTop)
    (hr : ∀ᶠ k in atTop, Regular (P k) 0) (hg : ∀ᶠ k in atTop, Gap (P k) c)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β) (hb : Tendsto b atTop (𝓝 β))
    (hu : ∀ᶠ k in atTop, 2 < b k*J/2)
    (hs : Tendsto (fun k => step (n k)*rate (P k)/(b k*J/2-2)) atTop (𝓝 0)) :
    Limit (fun k => system J Jz (P k)) b β (β*(J-Jz)) := by
  have hJ := hz.trans_lt hj
  have ha := mul_pos hβ (sub_pos.mpr hj)
  have hA := hb.mul_const (J-Jz)
  have hU := (hb.mul_const J).div_const 2
  have hK := scaleCost_tendsto hj hβ (by positivity : 0 < β*J/2) hc hb
  have he : Tendsto (fun k => precision (P k) (b k*J/2)) atTop (𝓝 0) := by
    have hh := (hU.pow 3).mul hs
    rw [mul_zero] at hh
    refine hh.congr fun k => ?_
    rw [precision]
    ring
  refine estimates_limit ?_ ha hb hA hK he
  have ht := ((price_tendsto 1 hK).const_mul 2).mul he
  rw [mul_zero] at ht
  filter_upwards [hr,hg,hn.eventually (eventually_gt_atTop 0),hb.eventually_const_lt hβ,
    hu,he.eventually_lt_const zero_lt_one,ht.eventually_lt hA ha] with k h hk hN hβ' hu' he' hs'
  exact finite h hk hN hc hβ' hz hj hu' he'.le hs'.le

theorem ordered (hn : Tendsto n atTop atTop)
    (hr : ∀ᶠ k in atTop, Regular (P k) 0) (hg : ∀ᶠ k in atTop, Gap (P k) c)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β) (hb : Tendsto b atTop (𝓝 β))
    (hu : 4 < β*J)
    (hf : Tendsto (fun k => frob (P k) / Real.sqrt (n k)) atTop (𝓝 0)) :
    Limit (fun k => system J Jz (P k)) b β (β*(J-Jz)) := by
  have hU := (hb.mul_const J).div_const 2
  have ht : 2 < β*J/2 := by linarith only [hu]
  refine ordered_side hn hr hg hc hz hj hβ hb (hU.eventually_const_lt ht) ?_
  have hh := (rate_tendsto hn hf).div (hU.sub_const 2) (sub_pos.mpr ht).ne'
  rw [zero_div] at hh
  exact hh

theorem susceptibility_limit (hn : Tendsto n atTop atTop)
    (hr : ∀ᶠ k in atTop, Regular (P k) 0) (hg : ∀ᶠ k in atTop, Gap (P k) c)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β) (hb : Tendsto b atTop (𝓝 β))
    (hu : 4 < β*J)
    (hf : Tendsto (fun k => frob (P k) / Real.sqrt (n k)) atTop (𝓝 0)) :
    Tendsto (fun k => susceptibility (GraphDynamics.xxz 0 J Jz (P k)) (jz (n k)) (b k))
      atTop (𝓝 ((J-Jz)⁻¹)) := by
  have hs := (ordered hn hr hg hc hz hj hβ hb hu hf).susceptibility
  rw [show β / (β*(J-Jz)) = (J-Jz)⁻¹ by field_simp] at hs
  exact hs

end Squeezing.GraphEnergy.Gaussian
