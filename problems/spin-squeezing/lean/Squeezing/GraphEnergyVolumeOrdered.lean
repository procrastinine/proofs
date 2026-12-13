module

public import Squeezing.GraphEnergyVolumeAnnulus
public import Squeezing.GraphEnergyVolumeColumns
public import Squeezing.GraphEnergyMeanGibbs

@[expose] public section

/-!
# Uniform lower pressure throughout the ordered phase

An annulus contains enough distinguishable product states to contribute
half the logarithm of the volume. Near the transition the annulus widens
as its radius shrinks, so the error stays bounded there.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Volume
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace
open Finset

open Exchange ThermalQuench GraphDynamics GibbsSymmetry
variable {N : ℕ} {x y p β J Jz : ℝ} {A : Single} {i j : Fin N}
variable {P : Mat N}

variable {c m δ : ℝ}


def pressureCost (δ : ℝ) := lowerCost + 16/δ

theorem pressure_lower (h : Regular P c) (hn : 2 ≤ N)
    (hp : Phase (β*J/2) m) (hδ : 0 < δ)
    (hu : (2*m)^2 ≤ 1-2*δ) (hs : 4*Gaussian.step N ≤ δ) :
    N*Layer.Thermal.pressure (β*J/2) m + Real.log (width N (β*J/2)) - pressureCost δ ≤
      ProductEnergy.logZ (xxz 0 J Jz P) β := by
  let u := β*J/2
  have hN : 0 < N := by omega
  rcases le_or_gt u 2 with ht|ht
  · have hm : m=0 := le_antisymm (not_lt.mp (mt hp.ordered_iff.mp ht.not_gt)) hp.bounds.1
    rw [hm,show Layer.Thermal.pressure (β*J/2) 0 = Real.log 2 by
      simp [Layer.Thermal.pressure],pressureCost]
    linarith only [lower h hn J Jz β,show (0:ℝ) < 16/δ by positivity]
  obtain ⟨e,S,hx,hy,hS,hT⟩ := split_basis hn
  let H := xxz 0 J Jz P
  let q := fun z => expval (base H β) (e z)
  let D := ProductEnergy.gibbsFrame (ferro_symm J Jz P) β
  have hq (z) : 0 < q z := DiagonalPressure.pos e z D
  have ht' : ∑ z, q z = 1 := D.density.trace_in e
  obtain ⟨M,L,d,hM,hL,hr,hg⟩ := ring_trials hN (2*m)
  obtain ⟨i,j,hw⟩ := select_column hM hL (Real.sqrt_nonneg _) hr d hq ht'
    (record S) (record Sᶜ)
  let E := column d (record S) (record Sᶜ) i j
  have hl : Real.log (width N u) + Real.log (weight q E) ≤ Real.log (4*lineCost^2) := by
    rw [←Real.log_mul (width_pos hN u).ne' (weight_pos hq E).ne']
    apply Real.log_le_log (mul_pos (width_pos hN u) (weight_pos hq E))
    rw [width_of_ordered N ht.le]
    exact hw.trans (by linarith only [sq_nonneg lineCost])
  obtain ⟨p,a,b,hm,hg',ha,hi,hj⟩ := hg i j
  have hb : p^2 ≤ 1-δ := by linarith only [hg',hu,hs]
  have hp' : |p| < 1 := by rw [abs_lt]; constructor <;> nlinarith only [hb,hδ]
  obtain ⟨B,hB⟩ := axis_basis N ha
  have hB' : Tilted B a b := hB
  have h₁ := hB'.record_error hp' x_axis (projection_x a b) hx hN hS
  have h₂ := hB'.record_error hp' y_axis (projection_y a b) hy hN hT
  rw [hi] at h₁
  rw [hj] at h₂
  have hE : (∑ z, expval (trial B p) (e z)*E z) ≤ 6 := by
    simp only [E,column,mul_add,sum_add_distrib]
    linarith only [h₁,h₂]
  have h₃ := ordered_score hN hp ht.le hm hδ hb hg'
  have h₄ := hB'.pressure h hp' ha J Jz β e E
  change N*Layer.Thermal.pressure u m + Real.log (width N u) -
    (7+Real.log (4*lineCost^2)+16/δ) ≤ ProductEnergy.logZ H β
  change N*spinEntropy p + N*u*p^2/4 - (∑ z, expval (trial B p) (e z)*E z) -
    Real.log (weight q E) ≤ ProductEnergy.logZ H β at h₄
  change N*Layer.Thermal.pressure u m - 16/δ ≤ N*spinEntropy p + N*u*p^2/4 at h₃
  linarith only [hl,hE,h₃,h₄]

end Squeezing.GraphEnergy.Volume
