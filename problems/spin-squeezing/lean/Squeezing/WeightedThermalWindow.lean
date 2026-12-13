module

public import Squeezing.WeightedTransition

@[expose] public section

/-!
# The matched-temperature threshold and its exact boundary profile
-/

noncomputable section
namespace Squeezing.WeightedTorque
open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField ProductEnergy
open Velocity Velocity.Pointer TowerIdentity
open Ward hiding ad
open scoped InnerProductSpace
variable {N : ℕ} {σ L R A B G T : Op N} {x s t b z C K : ℝ}

open Layer.Thermal GraphDynamics
open GraphEnergy.Sharp (strength limit rate)
variable {P : Mat N} {J Jz β c m M : ℝ}
open DiffuseSpin (output product_density system_charge system_reflection iso_rot ferro_system)
open ProductCost (Action Transfer)
open Filter OAT CubicTime
open scoped Topology
variable {n : ℕ → ℕ} {T : ∀ i, Mat (n i+2)} {p r : ℝ}
open GraphEnergy.Sharp (initialRate)
open Polarization (Squeezes scaledInput boundaryTime Protocol Regime LogBound duration)
variable {u A F : ℝ} {b : ℕ → ℝ}
open Polarization (Tenth Score GainBound fifth)
open GraphCost (times best particles_top)
variable {γ t : ℕ → ℝ} {δ : ℝ}
open DiffuseSpin (Exact prepare experiment resolution)
open Polarization (boundary_pos boundary_sq fifth_top fifth_one fifth_two fifth_pow)
variable {M : ℕ → ℝ}

theorem critical_square (g : Diffuse T c) (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J)
    (hβ : 0 < β) (hγ : Tendsto γ atTop (𝓝 β)) (hf : Precision T (1/5))
    (he : ∀ᶠ k in atTop, Exact (T k) J Jz (γ k) (b k))
    (hδ : Tendsto (fun k => criticalDistance (n k) J (γ k)) atTop (𝓝 δ)) :
    Tendsto (fun k => scaledInput (n k) (b k)^2) atTop (𝓝 (3*δ/4)) := by
  obtain ⟨M,hm⟩ := DiffuseSpin.phase_path (hz.trans_lt hj) hβ hγ
  have ht := energy_profile g hc hz hj hβ hγ hf hm he
  have hd : Tendsto (fun k => boundaryTime (n k)*DiffuseSpin.excess J (γ k)) atTop (𝓝 (δ/2)) := by
    apply (hδ.div_const 2).congr
    intro k
    rw [distance_eq]; ring
  have hu := (hγ.mul_const J).div_const 2
  have hh := (DiffuseSpin.transition_continuous.tendsto _).comp hu
  have ha : Tendsto (fun k => DiffuseSpin.excess J (γ k)) atTop (𝓝 0) :=
    (hd.div_atTop (boundary_grows (grows g))).congr fun k => mul_div_cancel_left₀ _ (boundary_pos _).ne'
  have hb := hh.mul (hd.mul ha)
  rw [mul_zero,mul_zero] at hb
  have hp : Tendsto (fun k => 4*boundaryTime (n k)*M k^2 -
      3/2*(boundaryTime (n k)*DiffuseSpin.excess J (γ k))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ hb
    filter_upwards [hm] with k hk
    rw [show 4*boundaryTime (n k)*M k^2 - 3/2*(boundaryTime (n k)*DiffuseSpin.excess J (γ k)) =
      boundaryTime (n k)*(4*M k^2-3/2*DiffuseSpin.excess J (γ k)) by ring,abs_mul,abs_of_pos (boundary_pos _)]
    exact (mul_le_mul_of_nonneg_left (DiffuseSpin.phase_tangent hk) (boundary_pos _).le).trans_eq
      (by simp only [Function.comp_apply,DiffuseSpin.excess];ring)
  have hx := (ht.add hp).add (hd.const_mul (3/2))
  rw [zero_add,zero_add,show 3/2*(δ/2) = 3*δ/4 by ring] at hx
  exact hx.congr fun k => by ring

def matched (T : ∀ k, Mat (n k+2)) (J Jz : ℝ) (γ : ℕ → ℝ) (k : ℕ) :=
  prepare (T k) J Jz (γ k)

theorem critical_signal (g : Diffuse T c) (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J)
    (hβ : 0 < β) (hγ : Tendsto γ atTop (𝓝 β)) (hf : Precision T (1/5))
    (hδ : Tendsto (fun k => criticalDistance (n k) J (γ k)) atTop (𝓝 δ)) :
    Tendsto (fun k => scaledInput (n k) (matched T J Jz γ k)) atTop (𝓝 (Real.sqrt (3*δ/4))) := by
  have hp := DiffuseSpin.preparation g hz hj hβ hγ
  have he := critical_square (b:=matched T J Jz γ) g hc hz hj hβ hγ hf
    (hp.mono fun _ hk => hk.2.2.1) hδ
  exact he.sqrt.congr' (hp.mono fun _ hk => Real.sqrt_sq (Polarization.input_pos _ hk.1).le)

theorem thermal_decision (g : Diffuse T c) (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J)
    (hβ : 0 < β) (hγ : Tendsto γ atTop (𝓝 β)) (hf : Precision T (1/10)) (hC : 0 < C) :
    let ρ := fun k => experiment (T k) J Jz (γ k)
    let target := Tendsto (fun k => criticalDistance (n k) J (γ k)) atTop atTop
    (Squeezes (n:=n) ρ (fun k => C*Real.sqrt (particles (n k))) ↔ target) ∧
    (Squeezes (n:=n) ρ (fun k => C*boundaryTime (n k)) ↔ target) := by
  obtain ⟨u,hu,hu',hb⟩ := DiffuseSpin.interior g hz hj hβ hγ
  have hp := DiffuseSpin.preparation g hz hj hβ hγ
  have hh := thermal_top (b:=matched T J Jz γ) g hc hz hj hβ hγ (hf.smaller (grows g) (by norm_num))
    (hp.mono fun _ hk => hk.2.2.1) (hb.mono fun _ hk => hk.1)
  obtain ⟨h₁,h₂⟩ := window_decision g hc hz hj hu hu' hb hf hC
  exact ⟨h₁.trans hh,h₂.trans hh⟩

theorem thermal_zero (g : Diffuse T c) (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J)
    (hβ : 0 < β) (hγ : Tendsto γ atTop (𝓝 β)) (hf : Precision T (1/10))
    (hδ : Tendsto (fun k => criticalDistance (n k) J (γ k)) atTop (𝓝 0))
    (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ t ∈ times (n k) C, GainBound (experiment (T k) J Jz (γ k) t) ε := by
  obtain ⟨u,hu,hu',hb⟩ := DiffuseSpin.interior g hz hj hβ hγ
  obtain ⟨R,ha,hr,hs⟩ := controlled_window g hc hz hj hu hu' hb hf
  have ht := critical_signal g hc hz hj hβ hγ (hf.smaller (grows g) (by norm_num)) hδ
  rw [mul_zero,zero_div,Real.sqrt_zero] at ht
  exact ha.low hs hr.bounded C ht hε

theorem thermal_edge (g : Diffuse T c) (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J)
    (hβ : 0 < β) (hγ : Tendsto γ atTop (𝓝 β)) (hf : Precision T (1/10))
    (hδ : Tendsto (fun k => criticalDistance (n k) J (γ k)) atTop (𝓝 δ)) (hd : 0 < δ)
    (hC : 0 < C) :
    let ρ := fun k => experiment (T k) J Jz (γ k)
    let level₀ := Real.sqrt (3*δ/4)
    Tendsto (fun k => best (n:=n k) (ρ k) C) atTop (𝓝 (Optimal.minimum level₀)) ∧
    ∀ (t : ℕ → ℝ) (x : ℝ), (∀ᶠ k in atTop, 0 ≤ t k) → 0 < x →
      Tendsto (fun k => |(J-Jz)*t k/2|/boundaryTime (n k)) atTop (𝓝 x) →
      Tendsto (fun k => Mixed.cost (ρ k (t k))) atTop (𝓝 (Mixed.coefficient level₀ x)) ∧
      Tendsto (fun k => trialCost (ρ k (t k))) atTop (𝓝 (Mixed.coefficient level₀ x)) ∧
      (∀ᶠ k in atTop, Witness (ρ k (t k)) (trialCost (ρ k (t k)))) := by
  obtain ⟨u,hu,hu',hb⟩ := DiffuseSpin.interior g hz hj hβ hγ
  obtain ⟨R,ha,hr,_⟩ := controlled_window g hc hz hj hu hu' hb hf
  have ht := critical_signal g hc hz hj hβ hγ (hf.smaller (grows g) (by norm_num)) hδ
  have hl : 0 < Real.sqrt (3*δ/4) := by positivity
  have hw := hr.edge ha.size ha.positive ht hl
  exact ⟨ha.critical_minimum hw ht hl hC,fun _ _ => ha.crossover hw ht hl⟩

end Squeezing.WeightedTorque
