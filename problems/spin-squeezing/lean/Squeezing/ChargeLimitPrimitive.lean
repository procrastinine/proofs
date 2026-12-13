module

public import Squeezing.ChargeLimitDiagonal

@[expose] public section

/-!
# Even energies with prescribed midpoint increments
-/

noncomputable section
namespace Squeezing.ChargeLimit
open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField ProductEnergy
open Velocity hiding prepared
open Velocity.Pointer TowerIdentity
open Ward hiding ad
open scoped InnerProductSpace
open GibbsSymmetry Exchange FieldRotation HybridProduct SignedReadout ThermalTail SpinBath OAT
open Filter
open scoped Topology
variable {N : ℕ} {σ L R A B G T U F H : Op N} {p x h s t b z C u v q : ℝ}

open ChargeWave (phase norm_phase phase_add)
variable {f g : ℝ → ℝ} {a c y r w d m k : ℝ}

def halfSum (g : ℝ → ℝ) (x : ℝ) :=
  ∑ i ∈ Finset.range ⌊x⌋₊, g (x-1-i)

theorem halfSum_step (g : ℝ → ℝ) (x : ℝ) :
    halfSum g (x+1) - halfSum g x = if 0 ≤ x then g x else 0 := by
  unfold halfSum
  split
  next hx =>
    rw [Nat.floor_add_one hx,Finset.sum_range_succ',Nat.cast_zero,sub_zero,add_sub_cancel_right]
    simp only [Nat.cast_add,Nat.cast_one,show ∀ i : ℕ, x-((i:ℝ)+1)=x-1-i by intro i; ring]
    ring
  next hx =>
    simp [Nat.floor_eq_zero.mpr (show x+1 < 1 by linarith),
      Nat.floor_eq_zero.mpr (show x < 1 by linarith)]

def primitive (g : ℝ → ℝ) (x : ℝ) :=
  halfSum g (x+1/2) + halfSum g (-x+1/2)

theorem primitive_even (g : ℝ → ℝ) (x : ℝ) : primitive g (-x) = primitive g x := by
  rw [primitive,primitive,neg_neg,add_comm]

theorem primitive_step (hg : ∀ x, g (-x) = -g x) (m : ℝ) :
    primitive g (m+1) - primitive g m = g (m+1/2) := by
  have hl := halfSum_step g (m+1/2)
  have hr := halfSum_step g (-(m+1/2))
  rw [hg] at hr
  have he : (if 0 ≤ m+1/2 then g (m+1/2) else 0) -
      (if 0 ≤ -(m+1/2) then -g (m+1/2) else 0) = g (m+1/2) := by
    have h0 : g 0 = 0 := by
      have h1 := hg 0
      rw [neg_zero] at h1
      linarith
    rcases lt_trichotomy (m+1/2) 0 with h|h|h
    · rw [ite_eq_right (not_le.mpr h),ite_eq_left (neg_nonneg.mpr h.le),zero_sub,neg_neg]
    · rw [h]; simp [h0]
    rw [ite_eq_left h.le,ite_eq_right (not_le.mpr (neg_neg_of_pos h)),sub_zero]
  rw [primitive,primitive,show m+1+1/2=m+1/2+1 by ring,
    show -(m+1)+1/2 = -(m+1/2) by ring,show -m+1/2= -(m+1/2)+1 by ring]
  linear_combination hl - hr + he

end Squeezing.ChargeLimit
