module

public import Squeezing.GraphEnergyRadialUniform
public import Squeezing.GraphEnergyGaussianBalancePhase

@[expose] public section

/-!
# Joint Gaussian limits for varying temperatures up to the transition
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

theorem joint_ordered (hn : Tendsto n atTop atTop)
    (hr : ∀ᶠ k in atTop, Regular (T k) 0) (hg : ∀ᶠ k in atTop, Gap (T k) c)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β)
    (hb : Tendsto r atTop (𝓝 β)) (hm : Ordered (β*J/2) m)
    (hM : ∀ᶠ k in atTop, Ordered (r k*J/2) (M k))
    (hf : Tendsto (fun k => frob (T k) / Real.sqrt (n k)) atTop (𝓝 0)) :
    Tendsto (fun k => jointLaw (system J Jz (T k)).frame (r k) J (M k))
      atTop (𝓝 (normalPair (lengthVariance (β*J/2) m) (β*(J-Jz)))) := by
  have hu := supercritical hm
  have hU := (hb.mul_const J).div_const 2
  have hW := (hb.mul_const Jz).div_const 2
  have hM' := Gaussian.Balance.phase_limit hU (Or.inl hm)
    (M:=M) (hM.mono fun _ h => Or.inl h)
  have hQ := Gaussian.ordered hn hr hg hc hz hj hβ hb (by linarith only [hu]) hf
  have he := (Gaussian.rate_tendsto hn hf).div (slope_tendsto hU hM') (slope_pos hm).ne'
  rw [zero_div] at he
  exact joint_limit_of hn hr hg hc hz hj hβ hb hM hQ (ordered_variance hm hU hM')
    (variance_pos hm) (scaled_fourier_cost hm.positive (by gcongr) hc hU hW he)

theorem joint_critical (hn : Tendsto n atTop atTop)
    (hr : ∀ᶠ k in atTop, Regular (T k) 0) (hg : ∀ᶠ k in atTop, Gap (T k) c)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β)
    (hb : Tendsto r atTop (𝓝 β)) (hu : β*J=4)
    (hM : ∀ᶠ k in atTop, Ordered (r k*J/2) (M k))
    (hs : Tendsto (fun k => step (n k)*rate (T k)/(r k*J/2-2)) atTop (𝓝 0)) :
    Tendsto (fun k => jointLaw (system J Jz (T k)).frame (r k) J (M k))
      atTop (𝓝 (normalPair (3/8) (β*(J-Jz)))) := by
  have hU := (hb.mul_const J).div_const 2
  have hW := (hb.mul_const Jz).div_const 2
  have hi : β*J/2 = 2 := by linarith only [hu]
  rw [hi] at hU
  have hQ := Gaussian.ordered_side hn hr hg hc hz hj hβ hb
    (hM.mono fun _ h => supercritical h) hs
  have he := critical_precision hU hM hs
  have hv : β*Jz/2 < 2 := lt_of_lt_of_eq (by gcongr) hi
  exact joint_limit_of hn hr hg hc hz hj hβ hb hM hQ (critical_variance hU hM)
    (by norm_num) (scaled_fourier_cost (by norm_num : (0:ℝ) < 2) hv hc hU hW he)


end Squeezing.GraphEnergy.Radial
