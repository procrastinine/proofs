module

public import Squeezing.GraphSpinAngleLoss

@[expose] public section

/-!
# Transport of the angular shift under the compressed Hamiltonian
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

def drift (p : Parameters) :=
  45 * blockScale p * momentCoeff p.formScale p.slope p.slack

theorem drift_nonneg (p : Parameters) : 0 ≤ drift p :=
  mul_nonneg (mul_nonneg (by norm_num) (blockScale_pos p).le)
    (momentCoeff_nonneg p.form_pos.le p.slope_pos p.slack_pos.le)

theorem shift_flow (h : Admissible p K x z) (hn : 16 ≤ N) (hm : retained p N m)
    (hj : central N j) (hu : adjacent j u v) (hy : Below 0 y) (t : ℝ) :
    ‖shift s u v (propagator F t y) - propagator F t (shift s u v y)‖ ≤
      |t| * (drift p * localError (z-x) r₀ j / N * ‖y‖) := by
  apply duhamel (h.controlled.compress m).symm
  intro b
  refine (shift_current s h hn hm.2 hj hu _).trans ((mul_le_mul_of_nonneg_left
    (h.controlled.moment (held h hm) p.slope_pos p.slack_pos.le hy b)
    (mul_nonneg (by norm_num) (frequency_nonneg _ _ (GraphEnergy.cost_pos _ _ _).le _))).trans_eq ?_)
  have hn' : (0:ℝ) < N := Nat.cast_pos.mpr h.size
  have hr := cost_pos x x z
  unfold frequency drift
  field_simp
  ring

end Squeezing.GraphSpin.Angle
