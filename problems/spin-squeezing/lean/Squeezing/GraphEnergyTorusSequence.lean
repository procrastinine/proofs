module

public import Squeezing.GraphEnergyTorusCost
public import Squeezing.GraphCostSequence

@[expose] public section

/-!
# The three graph scales for periodic power laws

The input to the dynamical estimate is the cost of the three
nonuniform coupling matrices. Their size is little-oh of the square
root of the volume below 3d/4, and little-oh of the sixth root
below 7d/12. At the latter endpoint it is big-oh of the sixth root.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Torus
open Finset

open GraphCost OAT CubicTime Filter
open scoped Topology

variable {d : ℕ} {n L : ℕ → ℕ} [∀ k, NeZero (L k)] {p J Jz r : ℝ}

def strengths (e : ∀ k, Fin (n k+2) ≃ Point d (L k)) (p J Jz : ℝ) (k : ℕ) :=
  xxzCost (profile (e k) p) J Jz

theorem strength_power (e : ∀ k, Fin (n k+2) ≃ Point d (L k))
    (hd : 0 < d) (hp : 0 ≤ p) (hp' : p < d) (hz : 0 ≤ Jz) (hJ : Jz ≤ J)
    (hr : 0 < r) (h : 2*p ≤ d*(1+r)) (k : ℕ) :
    strengths e p J Jz k ≤ coefficient d p J r * (particles (n k))^r := by
  simpa only [strengths,Nat.cast_add,Nat.cast_ofNat,particles] using
    cost_power (e k) hd (side_two (e k)) hp hp' hz hJ hr h

theorem strength_limit (e : ∀ k, Fin (n k+2) ≃ Point d (L k))
    (hn : Tendsto n atTop atTop) (hd : 0 < d) (hp : 0 ≤ p) (hp' : p < d)
    (hz : 0 ≤ Jz) (hJ : Jz ≤ J) (hr : 0 < r) (h : 2*p < d*(1+r)) :
    Tendsto (fun k => strengths e p J Jz k / (particles (n k))^r) atTop (𝓝 0) := by
  obtain ⟨w,hw,hw',ht⟩ := inner_exponent hd hr h
  have hh := (tendsto_const_nhds (x:=coefficient d p J w)).div_atTop
    ((tendsto_rpow_atTop (sub_pos.mpr hw')).comp (particles_top hn))
  refine squeeze_zero (fun k => div_nonneg (xxzCost_pos _ _ _).le
    (Real.rpow_nonneg (size_pos _).le _)) (fun k => ?_) hh
  refine (div_le_div_of_nonneg_right (strength_power e hd hp hp' hz hJ hw ht k)
    (Real.rpow_nonneg (size_pos _).le r)).trans_eq ?_
  change _ = coefficient d p J w / particles (n k) ^ (r-w)
  rw [Real.rpow_sub (size_pos _),div_div_eq_mul_div]

theorem small (e : ∀ k, Fin (n k+2) ≃ Point d (L k))
    (hn : Tendsto n atTop atTop) (hd : 0 < d) (hp : 0 ≤ p) (h : p < 3*d/4)
    (hz : 0 ≤ Jz) (hJ : Jz ≤ J) :
    GraphCost.Small n (strengths e p J Jz) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  simp only [GraphCost.Small,Real.sqrt_eq_rpow]
  exact strength_limit e hn hd hp (by linarith) hz hJ (by norm_num) (by linarith)

theorem sixth (m : ℕ) : Real.sqrt (scale m) = particles m ^ (1/6:ℝ) := by
  rw [scale,Real.sqrt_eq_rpow,←Real.rpow_mul (size_pos _).le,
    show (1/3:ℝ)*(1/2)=1/6 by norm_num]

theorem sharp (e : ∀ k, Fin (n k+2) ≃ Point d (L k))
    (hn : Tendsto n atTop atTop) (hd : 0 < d) (hp : 0 ≤ p) (h : p < 7*d/12)
    (hz : 0 ≤ Jz) (hJ : Jz ≤ J) :
    Sharp n (strengths e p J Jz) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  simp only [Sharp,sixth]
  exact strength_limit e hn hd hp (by linarith) hz hJ (by norm_num) (by linarith)

theorem critical (e : ∀ k, Fin (n k+2) ≃ Point d (L k))
    (hd : 0 < d) (hp : 0 ≤ p) (h : p ≤ 7*d/12)
    (hz : 0 ≤ Jz) (hJ : Jz ≤ J) :
    Critical n (strengths e p J Jz) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  refine ⟨coefficient d p J (1/6),coefficient_pos hd (hz.trans hJ) (by norm_num) _,
    Eventually.of_forall fun k => ?_⟩
  have ht : 0 < strengths e p J Jz k := xxzCost_pos _ _ _
  rw [abs_of_pos ht,sixth,div_le_iff₀ (Real.rpow_pos_of_pos (size_pos _) _)]
  exact strength_power e hd hp (by linarith) hz hJ (by norm_num) (by linarith) k

end Squeezing.GraphEnergy.Torus
