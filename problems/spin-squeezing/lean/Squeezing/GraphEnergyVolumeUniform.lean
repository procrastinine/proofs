module

public import Squeezing.GraphEnergyVolumeOrdered

@[expose] public section

/-!
# An absolute pressure error, including the low-temperature limit

At large polarization a single horizontal readout already distinguishes
order √N points on a circle of constant polarization. Because the spin
length stays exactly optimal, the entropy need not have bounded curvature
near saturation.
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


theorem pressure_uniform (h : Regular P c) (hn : 2 ≤ N)
    (hp : Phase (β*J/2) m) (hδ : 0 < δ) (hu : (2*m)^2 ≤ 1-2*δ) :
    N*Layer.Thermal.pressure (β*J/2) m + Real.log (width N (β*J/2)) - pressureCost δ ≤
      ProductEnergy.logZ (xxz 0 J Jz P) β := by
  rcases le_or_gt (4*Gaussian.step N) δ with hs|hs
  · exact pressure_lower h hn hp hδ hu hs
  have hN : 0 < N := by omega
  have hr : Real.sqrt N ≤ 4/δ := by
    rw [le_div_iff₀ hδ,mul_comm]
    rw [Gaussian.step,←div_eq_mul_inv] at hs
    exact ((lt_div_iff₀ (by positivity)).mp hs).le
  have hl : 0 ≤ lowerCost := by
    have ht : 1 ≤ 4*lineCost^2 := by
      have hh : 1 ≤ lineCost := by
        rw [lineCost]
        linarith only [Real.add_one_le_exp 2]
      nlinarith only [hh]
    exact add_nonneg (by norm_num) (Real.log_nonneg ht)
  have hb : 4/δ ≤ 16/δ := div_le_div_of_nonneg_right (by norm_num) hδ.le
  rw [pressureCost]
  linarith only [Real.log_le_sub_one_of_pos (width_pos hN (β*J/2)),
    width_le hN (β*J/2),hr,hl,hb,MeanField.pressure_lower h hp Jz]

theorem circle_lower (h : Regular P c) (hn : 2 ≤ N)
    (hp : Phase (β*J/2) m) (hm : 1/4 ≤ m) :
    N*Layer.Thermal.pressure (β*J/2) m + Real.log (width N (β*J/2)) - lowerCost ≤
      ProductEnergy.logZ (xxz 0 J Jz P) β := by
  let u := β*J/2
  have hN : 0 < N := by omega
  let R := Real.sqrt N*(2*m)
  have hm' : 0 < m := by linarith only [hm]
  have hR : 0 < R := by unfold R; positivity
  let M := ⌊R⌋₊+1
  have hM : 0 < M := Nat.succ_pos _
  have hs : R ≤ (M:ℝ)*↑(1:ℕ) := by
    simpa only [M,Nat.cast_add,Nat.cast_one,mul_one] using (Nat.lt_floor_add_one R).le
  obtain ⟨e,S,hx,_,hS,_⟩ := split_basis hn
  let H := xxz 0 J Jz P
  let q := fun z => expval (base H β) (e z)
  let D := ProductEnergy.gibbsFrame (ferro_symm J Jz P) β
  have hq (z) : 0 < q z := DiagonalPressure.pos e z D
  have ht : ∑ z, q z = 1 := D.density.trace_in e
  obtain ⟨i,j,hw⟩ := select_column hM Nat.one_pos hR.le hs (fun _ => 0) hq ht
    (record S) (fun _ => 0)
  let E := column (fun _ => 0) (record S) (fun _ => 0) i j
  have hl : Real.log (width N u) + Real.log (weight q E) ≤ Real.log (4*lineCost^2) := by
    have hr : width N u ≤ 4*R := by
      apply (width_le hN u).trans
      unfold R
      linarith only [mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg N),Real.sqrt_nonneg N]
    rw [←Real.log_mul (width_pos hN u).ne' (weight_pos hq E).ne']
    apply Real.log_le_log (mul_pos (width_pos hN u) (weight_pos hq E))
    apply (mul_le_mul_of_nonneg_right hr (weight_pos hq E).le).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hw (by norm_num)
  let a := (i.val:ℝ)/R
  let b := Real.sqrt (1-a^2)
  have hi : (i.val:ℝ) ≤ R :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)).trans (Nat.floor_le hR.le)
  have ha : a^2+b^2 = 1 := by
    have ha₀ : 0 ≤ a := by unfold a; positivity
    have ha₁ : a ≤ 1 := (div_le_one hR).mpr hi
    rw [show b^2 = 1-a^2 from Real.sq_sqrt (by nlinarith only [ha₀,ha₁])]
    ring
  have he : Real.sqrt N*(a*(2*m)) = i.val := by
    rw [mul_left_comm]
    exact div_mul_cancel₀ _ hR.ne'
  have hp' : |2*m|<1 := by
    rw [abs_of_pos (by positivity)]
    linarith only [hp.bounds.2]
  obtain ⟨B,hB⟩ := axis_basis N ha
  have hB' : Tilted B a b := hB
  have h₁ := hB'.record_error hp' x_axis (projection_x a b) hx hN hS
  rw [he] at h₁
  have hE : (∑ z, expval (trial B (2*m)) (e z)*E z) ≤ 3 := by
    simpa [E,column,show j.val = 0 by omega] using h₁
  have h₄ := hB'.pressure h hp' ha J Jz β e E
  change N*Layer.Thermal.pressure u m + Real.log (width N u) -
    (7+Real.log (4*lineCost^2)) ≤ ProductEnergy.logZ H β
  change N*spinEntropy (2*m) + N*u*(2*m)^2/4 -
    (∑ z, expval (trial B (2*m)) (e z)*E z) -
    Real.log (weight q E) ≤ ProductEnergy.logZ H β at h₄
  have hs' : spinEntropy (2*m)+u*m^2 = Layer.Thermal.pressure u m := hp.entropy_eq
  linarith only [hl,hE,h₄,congrArg (fun t => (N:ℝ)*t) hs']

theorem pressure_all (h : Regular P c) (hn : 2 ≤ N) (hp : Phase (β*J/2) m) :
    N*Layer.Thermal.pressure (β*J/2) m + Real.log (width N (β*J/2)) - pressureCost (1/4) ≤
      ProductEnergy.logZ (xxz 0 J Jz P) β := by
  rcases le_total m (1/4) with hm|hm
  · exact pressure_uniform h hn hp (by norm_num) (by nlinarith only [hm,hp.bounds.1])
  rw [pressureCost]
  linarith only [circle_lower (Jz:=Jz) h hn hp hm]

end Squeezing.GraphEnergy.Volume
