module

public import Squeezing.WeightedDecision
public import Squeezing.PolarizationGeneralDecision

@[expose] public section

/-!
# Growing squared bond sums in the polarization window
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

def Precision (T : ∀ k, Mat (n k+2)) (r : ℝ) :=
  Tendsto (fun k => rate (T k) / particles (n k)^r) atTop (𝓝 0)

theorem small_bonds (hn : Tendsto n atTop atTop) (hr : 0 < r)
    (hf : Tendsto (fun k => frob (T k) / particles (n k)^r) atTop (𝓝 0)) :
    Precision T r := by
  have h := particles_top hn
  have hl := (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero.comp h
  have hc := (tendsto_const_nhds (x:=(1+Real.log 2))).div_atTop ((tendsto_rpow_atTop hr).comp h)
  have hb := (hc.add hf).add hl
  rw [zero_add,zero_add] at hb
  apply hb.congr
  intro i
  simp only [Function.comp_apply,Sharp.rate,Nat.cast_add,Nat.cast_ofNat]
  rw [Real.log_mul (by norm_num) (show ((n i:ℝ)+2) ≠ 0 from (size_pos (n i)).ne')]
  unfold particles
  ring

theorem actual_le (hN : 2 ≤ N) (hp : 0 ≤ p) (hu : p ≤ 1) : initialRate P p ≤ rate P := by
  have hh : (2:ℝ) ≤ N := by exact_mod_cast hN
  refine add_le_add le_rfl (Real.log_le_log (by positivity : (0:ℝ) < 2+N*p^2) ?_)
  linarith only [hh,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hu 2) (Nat.cast_nonneg N : (0:ℝ) ≤ N)]

theorem regime_budget (hf : Precision T (1/10)) (hA : 0 < A)
    (hb : ∀ᶠ k in atTop, 0 < b k ∧ b k ≤ 1) :
    Tenth n (fun k => A*initialRate (T k) (b k)) := by
  have hv (k : ℕ) : 0 ≤ A*initialRate (T k) (b k) :=
    mul_nonneg hA.le (zero_le_one.trans (Sharp.actual_one _ _))
  have he := Tendsto.const_mul A hf
  rw [mul_zero] at he
  refine ⟨Eventually.of_forall hv,squeeze_zero' (Eventually.of_forall fun k =>
    div_nonneg (hv k) (Real.rpow_nonneg (size_pos _).le _)) ?_ he⟩
  filter_upwards [hb] with k hk
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (actual_le (by omega) hk.1.le hk.2) hA.le) (Real.rpow_nonneg (size_pos _).le _)

theorem graph_score (hb : ∀ᶠ k in atTop, 0 < b k ∧ b k ≤ 1) (T : ∀ k, Mat (n k+2))
    (J Jz : ℝ) : Score (n:=n) (fun k => output (xxz 0 J Jz (T k)) (b k)) b := by
  filter_upwards [hb] with k hk t
  exact DiffuseSpin.score_floor (by omega) (ferro_symm J Jz (T k))
    (charge _ _ _) hk.1.le hk.2 t

theorem controlled_window (g : Diffuse T c) (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J)
    (hu : 0 < u) (hu' : u < 1) (hb : ∀ᶠ k in atTop, 0 < b k ∧ b k ≤ u)
    (hf : Precision T (1/10)) :
    let ρ := fun k => DiffuseSpin.output (xxz 0 J Jz (T k)) (b k)
    ∃ R, Protocol (n:=n) ρ b (J-Jz) R ∧ Tenth n R ∧ Score (n:=n) ρ b := by
  obtain ⟨A,hA,ha⟩ := bounded_product g hc hz hj hu hu' hb
  exact ⟨_,ha,regime_budget hf hA ha.range,graph_score ha.range T J Jz⟩

theorem window_decision (g : Diffuse T c) (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J)
    (hu : 0 < u) (hu' : u < 1) (hb : ∀ᶠ k in atTop, 0 < b k ∧ b k ≤ u)
    (hf : Precision T (1/10)) (hC : 0 < C) :
    let ρ := fun k => DiffuseSpin.output (xxz 0 J Jz (T k)) (b k)
    let h := Tendsto (fun k => scaledInput (n k) (b k)) atTop atTop
    (Squeezes (n:=n) ρ (fun k => C*Real.sqrt (particles (n k))) ↔ h) ∧
    (Squeezes (n:=n) ρ (fun k => C*boundaryTime (n k)) ↔ h) := by
  obtain ⟨R,ha,hr,hs⟩ := controlled_window g hc hz hj hu hu' hb hf
  exact ha.scored_decision hs hr hC

open GraphEnergy.Torus
variable {d : ℕ} {α : ℝ}

theorem powers_precision (hd : 0 < d) (ha : 0 ≤ α) (hh : α < 11*d/20) :
    Precision (n:=extra d) (fun i => Torus.profile (label hd i) α) (1/10) :=
  rate_power (label hd) (extra_top hd) hd ha (by norm_num) (by linarith)

theorem powers_window (hd : 0 < d) (ha : 0 ≤ α) (hh : α < 11*d/20)
    (hz : 0 ≤ Jz) (hj : Jz < J) (hu : 0 < u) (hu' : u < 1)
    (hb : ∀ᶠ k in atTop, 0 < b k ∧ b k ≤ u) (hC : 0 < C) :
    let ρ := fun k => DiffuseSpin.output (power hd α J Jz k) (b k)
    let h := Tendsto (fun k => scaledInput (extra d k) (b k)) atTop atTop
    (Squeezes (n:=extra d) ρ (fun k => C*Real.sqrt (particles (extra d k))) ↔ h) ∧
    (Squeezes (n:=extra d) ρ (fun k => C*boundaryTime (extra d k)) ↔ h) := by
  have hv : α < d := by linarith only [hh,ha]
  exact window_decision (diffuse (label hd) (extra_top hd) hd ha hv)
    (gap_pos hd hv) hz hj hu hu' hb (powers_precision hd ha hh) hC

end Squeezing.WeightedTorque
