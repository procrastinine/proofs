module

public import Squeezing.ChargeLimitPoint
public import Squeezing.ChargeLimitSignal

@[expose] public section

/-!
# Mixed-state noise of the optimized charge phase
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

open DiffuseSpin (detector)

theorem square_three (hu : 0 < u) (m a b : ℝ) :
    (|m|+(a+b))^2 ≤ (1+1/u)*m^2 + 2*(1+u)*(a^2 + b^2) := by
  have ha : 0 ≤ (|m|-u*(a+b))^2/u := by positivity
  have h := mul_nonneg (show 0 ≤ 1+u by positivity) (sq_nonneg (a-b))
  apply sub_nonneg.mp
  rw [←sq_abs m]
  exact (add_nonneg ha h).trans_eq (by field_simp; ring)

theorem measured (hn : 0 < (N:ℝ)) (hr : 0 ≤ r) (hr' : r < 1)
    (hu : 0 < u) (hk : 1 ≤ r*u) :
    avg N (fun m => ‖ChargeWave.read N (phased (shape r (unitSlope N u))) 1 (-(√N/u)) m‖^2) ≤
      (1+1/u)*(N/4:ℝ) + 2*(1+u)*((√N/(2*u)*slope r)^2 +
        (N/(2*u))^2 * (8 * Real.exp (-((r*u)^2/2)))) := by
  have he (m : ℝ) :
      ‖ChargeWave.read N (phased (shape r (unitSlope N u))) 1 (-(√N/u)) m‖^2 ≤
        (1+1/u)*m^2 + 2*(1+u)*((√N/(2*u)*slope r)^2 +
          (N/(2*u))^2 * excess N (r*u) m ^ 2) := by
    have h := read_scaled hn hr hr' hu m
    rw [←mul_pow (a:=(N:ℝ)/(2*u)) (b:=excess N (r*u) m)]
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (square_three hu ..)
  refine (avg_le N he).trans ?_
  rw [avg_add,avg_mul,avg_mul,avg_add,avg_const,avg_mul,
    show avg N (fun m => m^2) = (N:ℝ)/4 from BinomialMoment.second N]
  gcongr
  exact excess_second hn hk

def extra (r : ℝ) := 1 + 4*((slope r)^2+8)

theorem variance_bound (hn : 2 ≤ N) (hr : 0 ≤ r) (hr' : r < 1)
    (hp : 0 ≤ p) (hb : p ≤ 1) (hu : 1 ≤ u) (hk : 1 ≤ r*u)
    (ht : N*p^2 * Real.exp (-((r*u)^2/2)) ≤ 1) :
    detector (shaped N (shape r (unitSlope N u)) p) 1 (-(p*(√N/u))) ^ 2 ≤
      1 + extra r/u := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hu' := lt_of_lt_of_le zero_lt_one hu
  have hp' : p^2 ≤ 1 := by nlinarith
  have hh := measured hn' hr hr' hu' hk
  rw [shaped_noise hn (shape_even _ _) hp hb]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hh (by positivity)) (sq_nonneg p))).trans ?_
  calc
    _ = 1 + p^2 /u + (2*(1+u)/u^2) *
        (p^2 * slope r ^ 2 + 8 * (N*p^2 * Real.exp (-((r*u)^2/2)))) := by
      rw [mul_pow (√N/(2*u)) (slope r),div_pow (√N),Real.sq_sqrt hn'.le]
      field_simp
      ring
    _ ≤ 1 + 1/u + (4/u)*(1 * slope r ^ 2 + 8 * 1) := by
      have he : 2*(1+u)/u^2 ≤ 4/u := by field_simp; linarith
      gcongr
    _ = _ := by unfold extra; ring

theorem contrast_bound (hn : 2 ≤ N) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hp : 0 ≤ p) (hu : 0 < u) :
    p*(1-4/u^2) ≤ magnetization (shaped N (shape r (unitSlope N u)) p) := by
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hn' : 0 < (N:ℝ) := by linarith
  refine le_trans ?_ (retained hn' hr hr' hp (unitSlope N u))
  apply mul_le_mul_of_nonneg_left _ hp
  apply sub_le_sub_left
  rw [unitSlope,div_pow,mul_pow,Real.sq_sqrt hn'.le]
  field_simp
  linarith

end Squeezing.ChargeLimit
