module

public import Squeezing.TiltedSpinGaussian

@[expose] public section

/-!
# All Gaussian charge moments along a sequence of volumes

The dimension, interaction and individual Gibbs state may vary freely
along the sequence. The magnetization density and the parameter in
the balance identities remain fixed.
-/

noncomputable section
namespace Squeezing.TiltedSpin

open ChainOperators Conjecture GuardHilbert HybridCasimir HybridGibbs
open Mixed MixedNoise GraphEnergy.Thermal ProductEnergy ProductEnergy.Collective
open GibbsSymmetry TowerIdentity
open Velocity hiding rms
open GraphCost hiding initial
open Finset
open Complex (I)
open scoped InnerProductSpace

variable {N k l : ℕ} {K T U V σ : Op N} {β J m A a p : ℝ}

open Filter
open scoped Topology

structure Source {n : ℕ → ℕ} (ρ : ∀ i, Op (n i)) (m p : ℝ) (B : ℕ → ℝ) : Prop where
  size : Tendsto n atTop atTop
  state : ∀ᶠ i in atTop, Selected (ρ i) m p B

variable {n : ℕ → ℕ} {ρ : ∀ i, Op (n i)} {B : ℕ → ℝ}

theorem source_peak {L : ∀ i, Op (n i)} (hn : Tendsto n atTop atTop)
    (h : ∀ᶠ i in atTop, Rotational (L i) ∧ Peak (L i) β J m A) :
    Source (fun i => initial (L i) β J m) m (Real.tanh (β*J/2*m)) (wordBound (β*J/2) m A) := by
  refine ⟨hn,?_⟩
  filter_upwards [hn.eventually (eventually_gt_atTop 0),h] with i hi hj
  exact selected_peak hi hj.1 hj.2

theorem eps_limit (hn : Tendsto n atTop atTop) :
    Tendsto (fun i => ε (n i)) atTop (𝓝 0) :=
  (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)).inv_tendsto_atTop

namespace Source

variable (h : Source ρ m p B)
include h

theorem volume : ∀ᶠ i in atTop, 0 < n i := h.size.eventually (eventually_gt_atTop _)

theorem m_pos : 0 < m := h.state.exists.choose_spec.radius

theorem p_pos : 0 < p := h.state.exists.choose_spec.parameter

theorem v_pos : 0 < variance m p := variance_pos h.m_pos h.p_pos

theorem moment (k : ℕ) : Tendsto (fun i => mean (ρ i) (dz (n i)^k)) atTop
    (𝓝 (gaussian (variance m p) k)) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h.state] with i hi
    rw [pow_zero,mean_one hi.trace,gaussian]
  | one =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h.state] with i hi
    rw [hi.first,gaussian]
  | more k ih _ =>
    have hs : Tendsto (fun i => mean (ρ i) (dz (n i)^(k+2)) -
          ((k:ℝ)+1)*variance m p*mean (ρ i) (dz (n i)^k)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      have he := (eps_limit h.size).const_mul (((k:ℝ)+1)*B (k+1)/(2*p))
      rw [mul_zero] at he
      refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ he
      filter_upwards [h.state,h.volume] with i hi hn
      exact hi.step hn k
    have hh := hs.add (ih.const_mul (((k:ℝ)+1)*variance m p))
    simpa only [sub_add_cancel,zero_add,gaussian] using hh

theorem second : Tendsto (fun i => mean (ρ i) (dz (n i)^2)) atTop (𝓝 (variance m p)) := by
  simpa [gaussian] using h.moment 2

theorem fourth : Tendsto (fun i => mean (ρ i) (dz (n i)^4)) atTop (𝓝 (3*(variance m p)^2)) := by
  convert h.moment 4 using 2
  norm_num [gaussian]
  ring

theorem sixth : Tendsto (fun i => mean (ρ i) (dz (n i)^6)) atTop (𝓝 (15*(variance m p)^3)) := by
  convert h.moment 6 using 2
  norm_num [gaussian]
  ring

theorem tangent : Tendsto (fun i => mean (ρ i) (dy (n i)^2)) atTop (𝓝 (variance m p)) := by
  refine h.second.congr' ?_
  filter_upwards [h.state] with i hi using hi.scaled_isotropic.symm

end Source

end Squeezing.TiltedSpin
