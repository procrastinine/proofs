module

public import Squeezing.GraphEnergyGaussianBalancePacketTorque
public import Squeezing.GraphEnergyGaussianBalanceSecondConstants
public import Squeezing.GraphEnergyGaussianBalanceConstants

@[expose] public section

/-!
# Convergence of the finite-volume error estimates

The graph rate may grow with volume. Sufficient conditions for a
vanishing error are that the rate and its product with the time
window both grow more slowly than the square root of the volume.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian.Balance
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

namespace Packet

open Finset
variable {n : ℕ → ℕ} {P : ∀ k, Mat (n k)} {J Jz β c u m θ D K : ℝ}
  {b U M Θ L R A : ℕ → ℝ}
variable {t e X Y : ℕ → ℝ} {C : ℝ}


theorem fit_cost_limit (ht : 0 < θ) (h : Tendsto Θ atTop (𝓝 θ)) :
    Tendsto (fun i => fitCost (Θ i)) atTop (𝓝 (fitCost θ)) := by
  have hh := ((tendsto_const_nhds (x:=(1:ℝ))).div h ht.ne').const_add 1
  exact hh.add ((((allowance_limit h).mul hh).const_add 1).div
    (stiffness_limit h) (stiffness_pos ht).ne')

theorem fit_price_limit (ht : 0 < θ) (h : Tendsto Θ atTop (𝓝 θ))
    (hc : Tendsto A atTop (𝓝 C)) (hd : Tendsto L atTop (𝓝 D))
    (h₀ : 0 < m) (hm : Tendsto M atTop (𝓝 m))
    (he : Tendsto e atTop (𝓝 0)) (hx : Tendsto X atTop (𝓝 0)) :
    Tendsto (fun i => fitPrice (Θ i) (A i) (L i) (M i) (e i) (X i)) atTop (𝓝 0) := by
  have hp := ((moment_bound_limit h ht 1).const_add 2).const_mul 2
  have hu := ((((hc.pow 2).const_mul 2).add hc).const_add 1).const_mul 20
  have hs := ((hc.const_add 1).mul ((hd.const_mul 4).div (hm.pow 4)
    (pow_pos h₀ 4).ne')).add hc
  have hi := ((tendsto_const_nhds (x:=(2:ℝ))).div (hm.pow 2) (pow_pos h₀ 2).ne')
  have hv := (fit_cost_limit ht h).mul ((he.const_mul 4).add ((h.rexp.const_mul 2).mul hx))
  have hw := ((hp.mul ((hv.add (hu.mul hx)).const_mul 2)).mul hi).add (hp.mul (hs.mul hx))
  simpa only [mul_zero,zero_mul,add_zero] using! hw

theorem angle_cost_limit (ht : 0 < θ) (h : Tendsto Θ atTop (𝓝 θ))
    (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun i => angleCost (Θ i) (e i)) atTop (𝓝 0) := by
  have hu := (moment_bound_limit h ht 1).const_add 1
  have hw := (((he.mul ((he.add hu).const_mul 2)).sqrt).add
    (hu.mul he).sqrt).add (hu.mul he.sqrt)
  simpa only [mul_zero,zero_mul,add_zero,Real.sqrt_zero] using! hw

theorem moving_price_limit (hb : Tendsto b atTop (𝓝 β)) (hβ : 0 < β)
    (hz : 0 ≤ Jz) (hj : Jz < J) (hc : 0 < c)
    (hx : Tendsto X atTop (𝓝 0)) (hy : Tendsto Y atTop (𝓝 0)) :
    Tendsto (fun i => movingPrice J Jz (b i) c (X i) (Y i)) atTop (𝓝 0) := by
  have hu := half_pos (mul_pos hβ (hz.trans_lt hj))
  have ht := hb.mul_const (J-Jz)
  have hs : Tendsto (fun i => torqueCost J Jz (b i) c) atTop
      (𝓝 (torqueCost J Jz β c)) :=
    WeightedTorque.prefactor_tendsto hj hu hc hb (limit_tendsto Jz hu hc hb)
  have hp := (hb.div_const 2).mul (ht.div_const 2).rexp
  have he := ((hs.pow 2).const_mul 32).mul (((hp.pow 2).mul hx).add hy)
  simpa only [mul_zero,add_zero] using! he

theorem graph_fit_limit (hb : Tendsto b atTop (𝓝 β)) (hβ : 0 < β)
    (hz : 0 ≤ Jz) (hj : Jz < J) (hc : 0 < c)
    (h₀ : 0 < m) (hm : Tendsto M atTop (𝓝 m))
    (he : Tendsto e atTop (𝓝 0)) (hx : Tendsto X atTop (𝓝 0)) :
    Tendsto (fun i => graphFit J Jz (b i) c (M i) (e i) (X i)) atTop (𝓝 0) := by
  have hu := half_pos (mul_pos hβ (hz.trans_lt hj))
  have ht := hb.mul_const (J-Jz)
  have ha := mul_pos hβ (sub_pos.mpr hj)
  have hU := (hb.mul_const J).div_const 2
  have hd := multiplier_tendsto hu hc hU
  have hr := radialCost_tendsto hu hc hU ((hb.mul_const Jz).div_const 2)
  exact fit_price_limit ha ht ((hd.abs.add_const 1).div (ht.div_const 2) (half_pos ha).ne')
    hr h₀ hm he hx


theorem graph_window (hn : Tendsto n atTop atTop)
    (hr : ∀ᶠ i in atTop, Regular (P i) 0) (hg : ∀ᶠ i in atTop, Gap (P i) c)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β)
    (hb : Tendsto b atTop (𝓝 β)) (hu : 4 < β*J)
    (h : Tendsto (fun i => rate (P i)^2 / (n i:ℝ)) atTop (𝓝 0))
    (hw : Tendsto (fun i => t i^2*rate (P i)^2 / (n i:ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ (s : Ladders (n i)) (u : ℝ) (d : ℕ → ℂ) (K : ℕ → ℕ → Op (n i)),
      |u| ≤ |t i| → Weight (n i) d → Contracts K →
      deviation K d (b i*(J-Jz))
        (s.block (amplitude (system J Jz (P i)) (b i) (J-Jz) u)) < ε := by
  obtain ⟨m,M,_,hm,hM,h'⟩ := phase_selection ((hb.mul_const J).div_const 2)
    (by linarith only [hu] : 2 < β*J/2)
  have he := moving_price_limit hb hβ hz hj hc h hw
  have hf := graph_fit_limit hb hβ hz hj hc hm hM he h
  have hd := angle_cost_limit (mul_pos hβ (sub_pos.mpr hj)) (hb.mul_const (J-Jz)) hf
  filter_upwards [hr,hg,hn.eventually (eventually_gt_atTop 0),hb.eventually_const_lt hβ,
      h',hd.eventually_lt_const hε] with i hi hi' hn' hb' hm' hi''
  intro s u d K hu' hw' hk
  have hq : u^2 ≤ t i^2 := sq_le_sq.mpr hu'
  have he' := graph_energy hi hi' hn' hc hb' hz hj hm'.1 u
  have hv := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hq
    (sq_nonneg (rate (P i)))) (Nat.cast_nonneg (n i) : (0:ℝ) ≤ n i))
  exact (s.graph_packet hw' hk (amplitude_law (system J Jz (P i)).frame (b i) (J-Jz) u)
    hi hi' hn' hc hb' hz hj hm'.1 hm'.2 (he'.trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hv) (by positivity)))).trans_lt hi''

end Packet


end Squeezing.GraphEnergy.Gaussian.Balance
