module

public import Squeezing.GraphSpinAngleEdge

@[expose] public section

/-!
# A local error linear in the input charge, for both ladder directions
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

def localScale (p : Parameters) := 2*centralScale p + 64*edgeScale p

theorem localScale_pos (p : Parameters) : 0 < localScale p := by
  have := centralScale_pos p
  have := edgeScale_pos p
  unfold localScale
  positivity

theorem neighboring (h : 1+|chargeAt N j| ≤ 2*(1+|chargeAt N v|)) (W : Mat N)
    (hr : 0 ≤ r) : localError W r j ≤ 2*localError W r v := by
  unfold localError
  simp only [div_eq_mul_inv]
  linarith only [Sparse.gamma_nonneg W r,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hr) (inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) N))]

theorem central_step (ht : ladder T) (hn : 32 ≤ N) (hv : 32*|chargeAt N v| ≤ (N:ℝ)) :
    ∃ j u, Step s T j u v ∧ central N j ∧ 1+|chargeAt N j| ≤ 2*(1+|chargeAt N v|) := by
  have hn' : (32:ℝ) ≤ N := by exact_mod_cast hn
  rcases ht with rfl|rfl
  · exact ⟨v,v+1,Step.up s (by omega) v,by unfold central; linarith,
      by linarith [abs_nonneg (chargeAt N v)]⟩
  cases v with
  | zero =>
    simp only [GraphEnergy.Gaussian.Balance.site,Nat.cast_zero,zero_sub,abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)/2)] at hv
    linarith
  | succ v =>
    have hh : |chargeAt N v| ≤ |chargeAt N (v+1)| + 1 := by
      simpa only [site_next,abs_one,add_sub_cancel_right] using
        abs_sub (chargeAt N v+1) 1
    exact ⟨v,v,Step.down s (by omega) v,by unfold central; linarith,
      by linarith [abs_nonneg (chargeAt N (v+1))]⟩

theorem ladder_local (ht : ladder T) (h : Admissible p K x z)
    (hn : 32 ≤ N) (hm : retained p N m) (hy : Below 0 y) (hc : C N v y = y) (t : ℝ) :
    ‖deviation F t T y‖ ≤ |t| * (localScale p * localError (z-x) r₀ v * ‖y‖) := by
  have hr := GraphEnergy.cost_pos x x z
  have hg := localError_nonneg (z-x) hr.le v
  have hd := centralScale_pos p
  have he := edgeScale_pos p
  rw [localScale]
  rcases le_or_gt (32*|chargeAt N v|) (N:ℝ) with hv|hv
  · let s := GraphEnergy.Gaussian.Balance.Packet.ladders h.size
    obtain ⟨j,u,hj,hq,h₀⟩ := central_step s ht hn hv
    refine (Step.central_flow s hj h (by omega) hm hq hy hc t).trans ?_
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left (neighboring h₀ (z-x) hr.le) hd.le,
      mul_nonneg he.le hg]
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr h.size
  have hb : r₀ ≤ 32*localError (z-x) r₀ v := by
    have ha : r₀ ≤ 32*((1+|chargeAt N v|)*r₀/N) := by
      rw [←mul_div_assoc,le_div_iff₀ hN]
      linarith only [hr,mul_le_mul_of_nonneg_right hv.le hr.le]
    unfold localError
    linarith only [ha,Sparse.gamma_nonneg (z-x) r₀]
  refine (ladder_edge h hm ht hy t).trans ?_
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left hb he.le,mul_nonneg hd.le hg]

theorem ladder_charged (ht : ladder T) : ∃ b : ℝ, ProductEnergy.Charged (jz N) T b := by
  rcases ht with rfl|rfl
  · exact ⟨1,ProductEnergy.raising_charged N⟩
  exact ⟨-1,(ProductEnergy.raising_charged N).adjoint (GraphCost.axial_symmetric N)⟩

theorem deviation_neutral (ht : ladder T) (hh : Commute (jz N) H) (t : ℝ) :
    Commute (jz N) (star (deviation H t T)*deviation H t T) := by
  obtain ⟨d,hd⟩ := ladder_charged ht
  have hp : ad (jz N) (propagator H t) = 0 :=
    sub_eq_zero.mpr (propagator_commutes hh.symm t).symm.eq
  have hr : ad (jz N) (radial N) = 0 :=
    sub_eq_zero.mpr (weight_commute _ (spin_invariant N).2.2).symm.eq
  have he : ProductEnergy.Charged (jz N) (deviation H t T) d := by
    unfold ProductEnergy.Charged deviation
    rw [map_sub,ad_mul,ad_mul,ad_mul,hp,hr,hd,zero_mul,mul_zero,add_zero,
      mul_zero,zero_add,zero_mul,zero_add,scalar_mul,mul_scalar,scalar_sub]
  exact he.neutral (GraphCost.axial_symmetric N)

end Squeezing.GraphSpin.Angle
