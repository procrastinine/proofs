module

public import Squeezing.ChargeLimitMidpoint
public import Squeezing.ChargeLimitOvershoot

@[expose] public section

/-!
# Local accuracy of the tilted spin measurement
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

theorem read_parts (N : ℕ) (m b v : ℝ) (L R U A B : ℂ)
    (he : A-B=2*Complex.I*v) :
    -Complex.I * ((N:ℂ)/4*(L-R) + (m:ℂ)/2*(L+R)) + (-(b:ℂ))*((m:ℂ)*U) =
    -Complex.I * ((N:ℂ)/4)*((L-A*U)-(R-B*U)) +
    (-Complex.I * ((m:ℂ)/2)*(L+R) + (((N:ℝ)/2*v-b*m:ℝ):ℂ)*U) := by
  push_cast
  linear_combination (-Complex.I * (N:ℂ) / 4 * U) * he
    - (N:ℂ) / 2 * (v:ℂ) * U * Complex.I_sq

theorem read_raw (N : ℕ) (m b v h : ℝ) (L R U A B : ℂ)
    (he : A-B=2*Complex.I*v) (hl : ‖L‖=1) (hr : ‖R‖=1) (hu : ‖U‖=1)
    (ha : ‖L-A*U‖ ≤ h) (hb : ‖R-B*U‖ ≤ h) :
    ‖-Complex.I * ((N:ℂ)/4*(L-R) + (m:ℂ)/2*(L+R)) + (-(b:ℂ))*((m:ℂ)*U)‖ ≤
      N/4*(h+h) + (|m| + |N/2*v-b*m|) := by
  rw [read_parts N m b v L R U A B he]
  apply (norm_add_le ..).trans
  apply add_le_add
  · rw [norm_mul,norm_mul,norm_neg,Complex.norm_I,one_mul,norm_div]
    norm_num
    exact mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (add_le_add ha hb)) (by positivity)
  apply (norm_add_le ..).trans
  simp only [norm_mul,norm_neg,Complex.norm_I,one_mul,norm_div,Complex.norm_real,
    Real.norm_eq_abs,hu,mul_one]
  have hh := norm_add_le L R
  rw [hl,hr] at hh
  norm_num
  linarith only [mul_le_mul_of_nonneg_left hh (abs_nonneg m)]

theorem read_point (N : ℕ) (hr : 0 ≤ r) (hr' : r < 1) (hd : 0 ≤ d) (m : ℝ) :
    ‖ChargeWave.read N (phased (shape r d)) 1 (-(N/2*d)) m‖ ≤
      N/4*(slope r*d) + (|m| + N/2 * max (|d*m|-r) 0) := by
  have he : ChargeWave.phase (bend r (d*m)) - ChargeWave.phase (bend r (-(d*m))) =
      2*Complex.I*(cut r (d*m):ℂ) := by
    rw [bend_odd hr,unit_phase,unit_phase,Real.cos_neg,Real.sin_neg,bend_sin hr hr'.le]
    push_cast
    ring
  rw [ChargeWave.read,Complex.ofReal_one,one_mul,Complex.ofReal_neg,ChargeWave.y]
  refine (read_raw N m _ _ _ _ _ _ _ _ he (phased_unit ..) (phased_unit ..) (phased_unit ..)
      (read_left hr hr' hd m) (read_right hr hr' hd m)).trans_eq ?_
  rw [show (N:ℝ)/2*cut r (d*m) - N/2*d*m = N/2*(cut r (d*m)-d*m) by ring,
    abs_mul,cut_cost hr,abs_of_nonneg (show 0 ≤ (N:ℝ)/2 by positivity)]
  ring

def unitSlope (N : ℕ) (u : ℝ) := 2/(u*√N)

theorem read_scaled (hn : 0 < (N:ℝ)) (hr : 0 ≤ r) (hr' : r < 1) (hu : 0 < u) (m : ℝ) :
    ‖ChargeWave.read N (phased (shape r (unitSlope N u))) 1 (-(√N/u)) m‖ ≤
      |m| + (√N/(2*u)*slope r + N/(2*u)*excess N (r*u) m) := by
  have hs : √N^2 = (N:ℝ) := Real.sq_sqrt hn.le
  have h1 : N/2*unitSlope N u = √N/u := by
    rw [unitSlope]
    field_simp
    nlinarith only [hs]
  have h2 : max (|unitSlope N u*m|-r) 0 = excess N (r*u) m / u := by
    rw [excess,show unitSlope N u*m = (2*m/√N)/u by unfold unitSlope; field_simp,
      abs_div,abs_of_pos hu]
    rw [←max_div_div_right hu.le,zero_div,sub_div,mul_div_cancel_right₀ _ hu.ne']
  rw [←h1]
  refine (read_point N hr hr' (show 0 ≤ unitSlope N u by unfold unitSlope; positivity) m).trans_eq ?_
  rw [h2]
  linear_combination slope r/2 * h1

end Squeezing.ChargeLimit
