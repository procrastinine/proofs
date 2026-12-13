module

public import Squeezing.GraphSpinAngleCentral

@[expose] public section

/-!
# Bounds up to the endpoints of a charge ladder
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

def edgeScale (p : Parameters) :=
  10*p.torqueScale*prefactor p.formScale p.slope p.slack + radialScale p

theorem edgeScale_pos (p : Parameters) : 0 < edgeScale p := by
  have := p.torque_pos
  have := prefactor_pos p
  exact add_pos (by positivity) (radialScale_pos p)

theorem restrict_commutator (hc : Commute (casimir N) T) (H : Op N) (m : ℕ) :
    restrict H m * T - T * restrict H m = restrict (H*T-T*H) m := by
  rw [restrict,restrict,mul_assoc _ (cut N m),(cut_commute m hc).eq,
    ←mul_assoc,←mul_assoc T,←mul_assoc T,←(cut_commute m hc).eq,mul_sub,sub_mul]
  simp only [mul_assoc]

theorem spin_flow (h : Admissible p K x z) (hm : retained p N m)
    (hc : Commute (casimir N) T) (ht : Controlled (torque T g) r₀ p.torqueScale)
    (hy : Below 0 y) (t : ℝ) :
    ‖T (propagator F t y) - propagator F t (T y)‖ ≤
      |t| * (10*p.torqueScale*(prefactor p.formScale p.slope p.slack*r₀*‖y‖)) := by
  apply duhamel (h.controlled.compress m).symm
  intro b
  have hv := (hy.mono (Nat.zero_le m)).propagate g b
  rw [restrict_commutator hc,restrict_apply,hv.fixed]
  exact (cut_norm m _).trans
    (h.controlled.torque_action (held h hm) p.slope_pos p.slack_pos.le hy ht b)

theorem restore_radius (h : Admissible p K x z) (hm : retained p N m)
    (hy : Below 0 y) (t : ℝ) :
    ‖radial N (propagator F t y)-propagator F t y‖ ≤
      min 1 |t| * radialScale p * r₀ * (slope N * ‖y‖) := by
  rw [radial_error]
  exact (mul_le_mul_of_nonneg_left (loss_bound h hm hy t) (slope_pos _).le).trans_eq (by ring)

theorem deviation_edge (h : Admissible p K x z) (hm : retained p N m)
    (hc : Commute (casimir N) T) (ht : Controlled (torque T g) r₀ p.torqueScale)
    (hz : ‖T‖ ≤ (N:ℝ)/2) (hy : Below 0 y) (t : ℝ) :
    ‖deviation F t T y‖ ≤ |t| * (edgeScale p*r₀*‖y‖) := by
  rw [deviation_eq]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (propagator F t (T y)) _).trans
  rw [norm_sub_rev (propagator F t _)]
  have hu := restore_radius h hm (hy.invariant hc) t
  have hs := slope_pos N
  have hr := radialScale_pos p
  have hk := GraphEnergy.cost_pos x x z
  have he : slope N*‖T y‖ ≤ ‖y‖ := by
    apply (mul_le_mul_of_nonneg_left ((T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hz (norm_nonneg _))) hs.le).trans
    linarith only [mul_le_mul_of_nonneg_right (slope_small N) (norm_nonneg y)]
  have hw : min 1 |t| * radialScale p*r₀*(slope N*‖T y‖) ≤
      |t| * radialScale p*r₀*‖y‖ := by
    gcongr
    exact min_le_right _ _
  exact (add_le_add (spin_flow h hm hc ht hy t) (hu.trans hw)).trans_eq
    (by unfold edgeScale; ring)

def ladder (T : Op N) := T=raising N ∨ T=star (raising N)

theorem deviation_sum (H : Op N) (t : ℝ) (b : ℂ) :
    deviation H t (jx N+b • jy N) = deviation H t (jx N) + b • deviation H t (jy N) := by
  simp only [deviation,add_mul,mul_add,scalar_mul,mul_scalar]
  module

theorem ladder_repr (ht : ladder T) :
    ∃ b : ℂ, ‖b‖ = 1 ∧ T = jx N+b • jy N := by
  rcases ht with rfl|rfl
  · exact ⟨I,Complex.norm_I,rfl⟩
  exact ⟨-I,by rw [norm_neg,Complex.norm_I],by rw [adjoint_raising,neg_smul I (jy N),sub_eq_add_neg]⟩

theorem ladder_edge (h : Admissible p K x z) (hm : retained p N m)
    (ht : ladder T) (hy : Below 0 y) (t : ℝ) :
    ‖deviation F t T y‖ ≤ |t| * (2*edgeScale p*r₀*‖y‖) := by
  obtain ⟨b,hb,rfl⟩ := ladder_repr ht
  rw [deviation_sum,add_apply,smul_apply]
  apply (norm_add_le _ _).trans
  rw [norm_smul,hb,one_mul]
  exact (add_le_add
    (deviation_edge h hm (spin_invariant N).1 h.torque_x (jx_norm N) hy t)
    (deviation_edge h hm (spin_invariant N).2.1 h.torque_y
      (transverse_norm N 1 0 (by norm_num)) hy t)).trans_eq (by ring)

end Squeezing.GraphSpin.Angle
