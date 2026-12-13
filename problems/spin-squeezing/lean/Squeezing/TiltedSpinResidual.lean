module

public import Squeezing.TiltedSpinWidth

@[expose] public section

/-!
# The cubic residual is asymptotically orthogonal to charge

The Gaussian moment limits and the exact transverse balance identity
give a normalized variance of one and a normalized cross term of zero,
uniformly over all sequences of real cubic coefficients.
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

variable {n : ℕ → ℕ} {ρ H : ∀ i, Op (n i)} {B : ℕ → ℝ}
  {t r c w E : ℕ → ℝ} {v : ℝ}

namespace Source

variable (d : Source ρ m p B)
include d

theorem target_variance (c : ℕ → ℝ) :
    let v := variance m p
    Tendsto (fun i => mean (ρ i) ((target (n i) v (c i))^2) / (width v (c i))^2)
      atTop (𝓝 1) := by
  let V := variance m p
  let Y := fun i => mean (ρ i) (dz (n i)^6) - 6*V*mean (ρ i) (dz (n i)^4) +
    9*V^2*mean (ρ i) (dz (n i)^2)
  have hh : Tendsto Y atTop (𝓝 (6*V^3)) := by
    have he := (d.sixth.sub (d.fourth.const_mul (6*V))).add (d.second.const_mul (9*V^2))
    rw [show 15*(variance m p)^3-6*V*(3*(variance m p)^2)+9*V^2*variance m p=6*V^3 by
      unfold V; ring] at he
    exact he
  refine (width_variance d.v_pos c d.second hh).congr' ?_
  filter_upwards [d.state] with i hi
  rw [hi.target_square]

theorem target_norm (c : ℕ → ℝ) :
    let v := variance m p
    Tendsto (fun i => rms (ρ i) (target (n i) v (c i)) / width v (c i)) atTop (𝓝 1) := by
  have hh := (d.target_variance c).sqrt
  rw [Real.sqrt_one] at hh
  refine hh.congr' ?_
  filter_upwards [d.state] with i hi
  have hp := width_pos d.v_pos (c i)
  rw [mean_square_rms hi.toDensity (target_star _ _ _),←div_pow,
    Real.sqrt_sq (div_nonneg Ward.prepared_nonneg hp.le)]

theorem target_cross (c : ℕ → ℝ) :
    let v := variance m p
    Tendsto (fun i => mean (ρ i) (target (n i) v (c i)*dz (n i)) / width v (c i))
      atTop (𝓝 0) := by
  have he := (d.fourth.sub (d.second.const_mul (3*variance m p))).neg
  rw [show -(3*(variance m p)^2-3*variance m p*variance m p)=0 by ring] at he
  refine (width_mul_zero d.v_pos c he).congr' ?_
  filter_upwards [d.state] with i hi
  rw [hi.target_cross]
  ring

theorem charge_norm : Tendsto (fun i => rms (ρ i) (dz (n i))) atTop
    (𝓝 (Real.sqrt (variance m p))) := by
  refine d.second.sqrt.congr' ?_
  filter_upwards [d.state] with i hi
  rw [mean_square_rms hi.toDensity (dz_star _),Real.sqrt_sq Ward.prepared_nonneg]

end Source

end Squeezing.TiltedSpin
