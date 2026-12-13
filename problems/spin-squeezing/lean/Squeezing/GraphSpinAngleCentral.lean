module

public import Squeezing.GraphSpinAngleRadius

@[expose] public section

/-!
# Comparing the two neighboring charge evolutions in the physical spin
-/

noncomputable section
namespace Squeezing.GraphSpin.Angle
variable {S q a b : ℝ} {d i j k l N : ℕ}

open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture
  GraphEnergy GraphEnergy.Sharp SpinTraces OAT Mixed
open Complex (I)
open scoped InnerProductSpace
variable {H T L R : Op N} {A B : Single} {W : Mat N}

open ProductEnergy (raising)
open GibbsSymmetry
open GraphEnergy.Gaussian.Balance (site_next site_injective)
open GraphEnergy.Gaussian.Balance.Packet (C C_star C_idem C_charge P_star P_C D edge Ladders)
local notation "chargeAt" => GraphEnergy.Gaussian.Balance.site
variable (s : Ladders N)

open GraphDynamics
open RotationSpectrum.Magnet (star_norm)
variable {p : Parameters} {K : Op N} {x z : Mat N} {r c : ℝ}

local notation "g" => generator K p.J x z
local notation "r₀" => GraphEnergy.cost x x z

open Velocity
variable {m u v : ℕ} {y : Space N}
local notation "F" => restrict g m

open GraphEnergy.Gaussian.Balance.Packet (C_commute)

def deviation (H : Op N) (t : ℝ) (T : Op N) :=
  T*propagator H t - radial N*propagator H t*T

def centralScale (p : Parameters) := 32*radialScale p+drift p

theorem centralScale_pos (p : Parameters) : 0 < centralScale p :=
  add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (radialScale_pos p)) (drift_nonneg p)

theorem deviation_eq (H : Op N) (t : ℝ) (T : Op N) (y : Space N) :
    deviation H t T y = T (propagator H t y) - radial N (propagator H t (T y)) := by
  rfl

theorem charge_flow (h : Admissible p K x z) (hy : C N v y = y) (t : ℝ) :
    C N v (propagator F t y) = propagator F t y := by
  have he := propagator_commutes (C_commute v (cut_charge
    (generator_charge h.exchange.rotation p.J x z) m)).symm t
  rw [←mul_apply_eq_comp,he.symm.eq,mul_apply_eq_comp,hy]

theorem height_flow (h : Admissible p K x z) (hn : 16 ≤ N) (hm : retained p N m)
    (hj : central N j) (hy : Below 0 y) (u v : ℕ) (t : ℝ) :
    let w := shift s u v (propagator F t y)
    ‖matrixElement N j w - (height N j 0:ℂ) • radial N w‖ ≤
      |t| * (32 * radialScale p * localError (z-x) r₀ j * ‖y‖) := by
  dsimp only
  have hv := (hy.mono (Nat.zero_le m)).propagate g t
  refine (height_error hn hm.2 hj (shift_below s u v hv)).trans
    ((mul_le_mul_of_nonneg_left ((shift_loss s _ _ _).trans (loss_bound h hm hy t))
      (by positivity)).trans ?_)
  have hs := radialScale_pos p
  have hr := GraphEnergy.cost_pos x x z
  calc
    _ ≤ 32*(1+|chargeAt N j|)/N * (|t| * radialScale p * r₀ * ‖y‖) := by
      gcongr
      exact min_le_right _ _
    _ = |t| * (32*radialScale p*((1+|chargeAt N j|)*r₀/N) * ‖y‖) := by ring
    _ ≤ _ := by
      have he : (1+|chargeAt N j|)*r₀/N ≤ localError (z-x) r₀ j :=
        le_add_of_nonneg_left (Sparse.gamma_nonneg _ _)
      gcongr

theorem change_flow (h : Admissible p K x z) (hn : 16 ≤ N) (hm : retained p N m)
    (hj : central N j) (hu : adjacent j u v) (hy : Below 0 y) (t : ℝ) :
    ‖(height N j 0:ℂ) • radial N (shift s u v (propagator F t y)) -
      (height N j 0:ℂ) • radial N (propagator F t (shift s u v y))‖ ≤
        |t| * (drift p * localError (z-x) r₀ j * ‖y‖) := by
  rw [←smul_sub,←map_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ height N j 0 from (top_step hn hj).1)]
  refine (mul_le_mul (top_step hn hj).2
    ((radial_norm _).trans (shift_flow s h hn hm hj hu hy t))
    (norm_nonneg _) (Nat.cast_nonneg N)).trans_eq ?_
  have hn' : (0:ℝ) < N := Nat.cast_pos.mpr h.size
  field_simp

theorem Step.central_flow (ht : Step s T j u v)
    (h : Admissible p K x z) (hn : 16 ≤ N) (hm : retained p N m)
    (hj : central N j) (hy : Below 0 y) (hc : C N v y = y) (t : ℝ) :
    ‖deviation F t T y‖ ≤ |t| * (centralScale p * localError (z-x) r₀ j * ‖y‖) := by
  rw [deviation_eq,ht.read s (charge_flow (m:=m) h hc t),ht.read s hc,
    height_zero _ (shift_below s u v hy),map_smul,map_smul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (height_flow s h hn hm hj hy u v t)
      (change_flow s h hn hm hj ht.edge hy t)).trans_eq (by unfold centralScale; ring))

end Squeezing.GraphSpin.Angle
