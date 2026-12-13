module

public import Squeezing.WeightedWindow

@[expose] public section

/-!
# Finite energy resolution of the temperature window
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

def criticalDistance (m : ℕ) (J β : ℝ) := boundaryTime m * max 0 (β*J-4)

theorem distance_eq (m : ℕ) (J β : ℝ) :
    criticalDistance m J β = 2 * (boundaryTime m * DiffuseSpin.excess J β) := by
  rw [criticalDistance,DiffuseSpin.excess]
  rcases le_total (β*J) 4 with hl|hl
  · rw [max_eq_left (by linarith only [hl] : β*J-4 ≤ 0),
      max_eq_left (by linarith only [hl] : β*J/2-2 ≤ 0)]
    ring
  rw [max_eq_right (by linarith only [hl] : 0 ≤ β*J-4),
    max_eq_right (by linarith only [hl] : 0 ≤ β*J/2-2)]
  ring

theorem boundary_grows (hn : Tendsto n atTop atTop) :
    Tendsto (fun k => boundaryTime (n k)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/5)).comp (particles_top hn)

theorem Precision.smaller (hf : Precision T r) (hn : Tendsto n atTop atTop) {w : ℝ}
    (hw : r < w) : Precision T w := by
  have he := Tendsto.div_atTop hf ((tendsto_rpow_atTop (sub_pos.mpr hw)).comp (particles_top hn))
  apply he.congr
  intro k
  rw [Function.comp_apply,div_div,←Real.rpow_add (size_pos _),add_sub_cancel]

theorem resolution_tenth (hf : Precision T (1/5)) (hn : Tendsto n atTop atTop) :
    Tendsto (fun k => resolution (T k)) atTop (𝓝 0) ∧
    Tendsto (fun k => boundaryTime (n k)*resolution (T k)) atTop (𝓝 0) := by
  have he := Tendsto.sqrt hf
  rw [Real.sqrt_zero] at he
  have hh : Tendsto (fun k => boundaryTime (n k)*resolution (T k)) atTop (𝓝 0) := by
    apply he.congr
    intro k
    have hx : (↑(n k+2:ℕ):ℝ) = particles (n k) := by simp [particles]
    have hl := boundary_pos (n k)
    rw [DiffuseSpin.resolution,hx,←Real.sqrt_sq hl.le,←Real.sqrt_mul (sq_nonneg _),←fifth_two]
    change Real.sqrt (rate (T k)/fifth (n k)) = _
    rw [←fifth_pow (n k)]
    have := Polarization.fifth_pos (n k)
    congr 1
    field_simp
  refine ⟨(hh.div_atTop (boundary_grows hn)).congr fun k => ?_,hh⟩
  exact mul_div_cancel_left₀ _ (boundary_pos _).ne'

theorem grows (g : Diffuse T c) : Tendsto n atTop atTop := by
  apply tendsto_atTop.mpr
  intro j
  filter_upwards [g.growing.eventually (eventually_ge_atTop (j+2))] with i hi
  exact Nat.le_of_add_le_add_right hi

theorem energy_profile (g : Diffuse T c) (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J)
    (hβ : 0 < β) (hγ : Tendsto γ atTop (𝓝 β)) (hf : Precision T (1/5))
    (hm : ∀ᶠ k in atTop, Phase (γ k*J/2) (M k))
    (he : ∀ᶠ k in atTop, Exact (T k) J Jz (γ k) (b k)) :
    Tendsto (fun k => scaledInput (n k) (b k)^2 - 4*boundaryTime (n k)*M k^2) atTop (𝓝 0) := by
  obtain ⟨ha,hr⟩ := resolution_tenth hf (grows g)
  have ht := DiffuseSpin.fine_match g hc hz hj hβ hγ hm he
    (Eventually.of_forall fun k => (boundary_pos (n k)).le) ha hr
  apply ht.congr
  intro k
  rw [scaledInput,mul_pow,boundary_sq]
  ring

theorem thermal_top (g : Diffuse T c) (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J)
    (hβ : 0 < β) (hγ : Tendsto γ atTop (𝓝 β)) (hf : Precision T (1/5))
    (he : ∀ᶠ k in atTop, Exact (T k) J Jz (γ k) (b k)) (hp : ∀ᶠ k in atTop, 0 < b k) :
    Tendsto (fun k => scaledInput (n k) (b k)) atTop atTop ↔
    Tendsto (fun k => criticalDistance (n k) J (γ k)) atTop atTop := by
  obtain ⟨M,hm⟩ := DiffuseSpin.phase_path (hz.trans_lt hj) hβ hγ
  have ht := energy_profile g hc hz hj hβ hγ hf hm he
  have hu := (hγ.mul_const J).div_const 2
  let B := β*J/2+1
  have hB : 0 < B := lt_trans (half_pos (mul_pos hβ (hz.trans_lt hj))) (lt_add_one _)
  have ha := ht.eventually_const_le (by norm_num : (-1:ℝ)<0)
  have hl := ht.eventually_le_const zero_lt_one
  have hh : ∀ᶠ k in atTop,
      scaledInput (n k) (b k)^2 ≤ 2*criticalDistance (n k) J (γ k)+1 ∧
      2*criticalDistance (n k) J (γ k) ≤ B^3*(scaledInput (n k) (b k)^2+1) := by
    filter_upwards [ha,hl,hm,hu.eventually_le_const (lt_add_one _)] with k h₁ h₂ hw hu'
    obtain ⟨hv,hx⟩ := DiffuseSpin.phase_size hw (B:=B) hu'
    rw [distance_eq,DiffuseSpin.excess]
    constructor
    · linarith only [h₂,mul_le_mul_of_nonneg_left hv (boundary_pos (n k)).le]
    linarith only [mul_le_mul_of_nonneg_left hx (boundary_pos (n k)).le,
      mul_le_mul_of_nonneg_left h₁ (pow_pos hB 3).le]
  constructor
  · intro h
    have hs := h.atTop_mul_atTop₀ h
    apply tendsto_atTop.mpr
    intro x
    filter_upwards [hh,hs.eventually (eventually_ge_atTop (2*x+1))] with k hk h'
    rw [←sq] at h'
    linarith only [hk.1,h']
  intro h
  apply tendsto_atTop.mpr
  intro x
  filter_upwards [hh,hp,h.eventually (eventually_ge_atTop (B^3*(x^2+1)/2))] with k hk hp' h'
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Polarization.input_pos _ hp').le
  apply le_of_mul_le_mul_left _ (pow_pos hB 3)
  linarith only [hk.2,h']

end Squeezing.WeightedTorque
