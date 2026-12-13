module

public import Squeezing.GraphEnergyRadialSpinLaw
public import Squeezing.GraphEnergyRadialTemperatures

@[expose] public section

/-!
# Gaussian spin-length fluctuations jointly with charge
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open Conjecture Exchange CollectiveTraces QuarticThermal QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι]

open Gaussian (step step_pos step_normal step_le system charge)
open MeanField Sharp
open Layer.Thermal (Ordered)
open RotationSpectrum (Magnet Wave empirical empirical_integral normal normal_char)
open MeasureTheory ProbabilityTheory
variable {P : Mat N} {u v c m L J Jz β : ℝ} {w : Magnet N} {α : ℝ → ℝ}

open Filter
open scoped Topology
variable {n : ℕ → ℕ} {T : ∀ k, Mat (n k)} {r U W M E : ℕ → ℝ}

theorem diffCost_limit (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J)
    (hβ : 0 < β) (hb : Tendsto r atTop (𝓝 β)) :
    Tendsto (fun k => diffCost J Jz (r k) c) atTop (𝓝 (diffCost J Jz β c)) := by
  have hu := half_pos (mul_pos hβ (hz.trans_lt hj))
  have ha := mul_pos hβ (sub_pos.mpr hj)
  have hU := (hb.mul_const J).div_const 2
  have ht : Tendsto (fun i => Gaussian.tailCost J Jz (r i) c) atTop
      (𝓝 (Gaussian.tailCost J Jz β c)) :=
    ((multiplier_tendsto hu hc hU).abs.add_const 1).div
      ((hb.mul_const (J-Jz)).div_const 2) (half_pos ha).ne'
  have hs := WeightedTorque.prefactor_tendsto hj hu hc hb (limit_tendsto Jz hu hc hb)
  exact ((hs.div_const (J-Jz)).const_mul (2*J+Jz)).add
    (((ht.const_mul 2).add_const 1).const_mul (J-Jz))

theorem spin_limit_of {μ : ProbabilityMeasure PairSpace} (hn : Tendsto n atTop atTop)
    (hr : ∀ᶠ k in atTop, Regular (T k) 0) (hg : ∀ᶠ k in atTop, Gap (T k) c)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β) (hb : Tendsto r atTop (𝓝 β))
    (hM : ∀ᶠ k in atTop, Phase (r k*J/2) (M k))
    (hs : Tendsto (fun k => step (n k)*rate (T k)) atTop (𝓝 0))
    (he : Tendsto (fun k => jointLaw (system J Jz (T k)).frame (r k) J (M k)) atTop (𝓝 μ)) :
    Tendsto (fun k => spinLaw (system J Jz (T k)).frame (r k) (M k)) atTop (𝓝 μ) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro z
  have hz' := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp he z
  simp only [jointLaw_char] at hz'
  simp only [spinLaw_char]
  apply hz'.congr_dist
  have hh := (((diffCost_limit hc hz hj hβ hb).div_const J).mul hs).abs.const_mul
    (2 * |(WithLp.ofLp z).1|)
  rw [mul_zero,abs_zero,mul_zero] at hh
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hh
  filter_upwards [hn.eventually (eventually_gt_atTop 0),hr,hg,hb.eventually_const_lt hβ,hM]
    with k hk h hgap hp hm
  rw [dist_comm,dist_eq_norm]
  exact spinChar_bound (system J Jz (T k)).frame h hgap hk hc hz hj hp hm _ _

theorem spin_ordered (hn : Tendsto n atTop atTop)
    (hr : ∀ᶠ k in atTop, Regular (T k) 0) (hg : ∀ᶠ k in atTop, Gap (T k) c)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β)
    (hb : Tendsto r atTop (𝓝 β)) (hm : Ordered (β*J/2) m)
    (hM : ∀ᶠ k in atTop, Ordered (r k*J/2) (M k))
    (hf : Tendsto (fun k => frob (T k) / Real.sqrt (n k)) atTop (𝓝 0)) :
    Tendsto (fun k => spinLaw (system J Jz (T k)).frame (r k) (M k))
      atTop (𝓝 (normalPair (lengthVariance (β*J/2) m) (β*(J-Jz)))) :=
  spin_limit_of hn hr hg hc hz hj hβ hb (hM.mono fun _ h => Or.inl h)
    (Gaussian.rate_tendsto hn hf) (joint_ordered hn hr hg hc hz hj hβ hb hm hM hf)

theorem spin_critical (hn : Tendsto n atTop atTop)
    (hr : ∀ᶠ k in atTop, Regular (T k) 0) (hg : ∀ᶠ k in atTop, Gap (T k) c)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β)
    (hb : Tendsto r atTop (𝓝 β)) (hu : β*J=4)
    (hM : ∀ᶠ k in atTop, Ordered (r k*J/2) (M k))
    (hs : Tendsto (fun k => step (n k)*rate (T k)/(r k*J/2-2)) atTop (𝓝 0)) :
    Tendsto (fun k => spinLaw (system J Jz (T k)).frame (r k) (M k))
      atTop (𝓝 (normalPair (3/8) (β*(J-Jz)))) := by
  refine spin_limit_of hn hr hg hc hz hj hβ hb (hM.mono fun _ h => Or.inl h) ?_
    (joint_critical hn hr hg hc hz hj hβ hb hu hM hs)
  have ht := hs.mul (((hb.mul_const J).div_const 2).sub_const 2)
  rw [zero_mul] at ht
  apply ht.congr'
  filter_upwards [hM] with k hk
  exact div_mul_cancel₀ _ (sub_pos.mpr (supercritical hk)).ne'


end Squeezing.GraphEnergy.Radial
