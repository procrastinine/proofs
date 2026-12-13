module

public import Squeezing.WeakAxisAngularEven

@[expose] public section

/-!
# The kinetic cost of the odd spin transition
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} {g c h t a : ℝ} {v w : Space N}

namespace Angular
open Pairs GraphSpin GraphSpin.Angle GraphEnergy.Sharp
open GibbsSymmetry (mul_scalar scalar_mul)
open GraphEnergy.Gaussian.Balance (site_next site_injective)
open GraphEnergy.Gaussian.Balance.Packet
  (C C_commute C_star C_idem C_charge P_star P_C Ladders ladders)
local notation "chargeAt" => GraphEnergy.Gaussian.Balance.site
variable {W : Mat N} {i j k l r : ℕ} {H T K : Op N} {q : ℝ}

open RotationSpectrum.Magnet (star_norm)
variable (π : Fin (r+1) ≃ Fin N)
variable {d : ℝ}


def cost (W : Mat N) (K : Op N) (d : ℝ) (j l : ℕ) (v : Space N) :=
  levelCost W j l * ‖v‖^2 + N*((l:ℝ)+1)^2*(d*expval K v)

theorem level_nn (W : Mat N) (j l : ℕ) : 0 ≤ levelCost W j l := by
  unfold levelCost
  positivity

theorem cost_lower (hw : ∀ y, expval (links π) y ≤ d*expval K y)
    (W : Mat N) (j l : ℕ) (v : Space N) :
    levelCost W j l * ‖v‖^2 ≤ cost W K d j l v := by
  have := (links_nn π v).trans (hw v)
  exact le_add_of_nonneg_right (by positivity)

theorem cost_nn (hw : ∀ y, expval (links π) y ≤ d*expval K y)
    (W : Mat N) (j l : ℕ) (v : Space N) : 0 ≤ cost W K d j l v :=
  (mul_nonneg (level_nn W _ _) (sq_nonneg _)).trans (cost_lower π hw W j l v)

theorem level_parts (W : Mat N) (j l : ℕ) :
    (l:ℝ)+1 ≤ amplitude W^2*((l:ℝ)+1) ∧
    amplitude W^2*((l:ℝ)+1) + ((l:ℝ)+1)^3/N ≤ levelCost W j l := by
  have ha := amp_one W
  refine ⟨le_mul_of_one_le_left (by positivity) (one_le_pow₀ ha),?_⟩
  unfold levelCost
  exact add_le_add (le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_right (by positivity))) le_rfl

theorem odd_mass (hw : Regular W) (hv : jz N v = (spin N l:ℂ) • v)
    (hk : ∀ y, expval (links π) y ≤ d*expval K y) (j : ℕ) :
    ((l:ℝ)-1)*expval (closeZ W) v + 3*l*‖v‖^2 ≤ 8*cost W K d j l v := by
  have hn : (0:ℝ) < N := by exact_mod_cast (π 0).pos
  have hp := charge_path (ℓ:=(l:ℝ)) hw π hn hv
  have hq : 0 ≤ expval (closeZ W) v := by
    rw [←quarter_mean (quarter_close W)]
    exact close_nn _ _
  obtain ⟨ha,hb⟩ := level_parts W j l
  have h₂ : (l:ℝ)^3 ≤ ((l:ℝ)+1)^3 := pow_le_pow_left₀ (by positivity)
    (le_add_of_nonneg_right zero_le_one) _
  have h₃ : (l:ℝ)^2 ≤ ((l:ℝ)+1)^2 := pow_le_pow_left₀ (by positivity)
    (le_add_of_nonneg_right zero_le_one) _
  have h₄ := (links_nn π v).trans (hk v)
  unfold cost
  have hx := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α:=ℝ) l)
  have hu := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h₂ hn.le) (sq_nonneg ‖v‖)
  have ht := mul_le_mul_of_nonneg_left (mul_le_mul h₃ (hk v) (links_nn π v) (sq_nonneg _)) hn.le
  simp only [div_eq_mul_inv] at hx hu hb
  linarith only [h₂,ht,hx,hu,hq,sq_nonneg ‖v‖,
    mul_le_mul_of_nonneg_right ha (sq_nonneg ‖v‖),
    mul_le_mul_of_nonneg_right hb (sq_nonneg ‖v‖),
    show 0 ≤ (l:ℝ)*‖v‖^2 by positivity,
    show 0 ≤ ((l:ℝ)+1)^3*(N:ℝ)⁻¹*‖v‖^2 by positivity]

theorem two_error (hw : ∀ y, expval (links π) y ≤ d*expval K y)
    (j l : ℕ) (hT : ‖T v‖^2 ≤ 8 * cost W K d j l v)
    (hH : ‖H‖ ≤ rowDefect W 0) :
    ‖((2:ℂ) • T - H) v‖^2 ≤ 66*cost W K d j l v := by
  have ha : ‖H‖ ≤ amplitude W := hH.trans (le_add_of_nonneg_left zero_le_one)
  have hx : ‖H v‖^2 ≤ cost W K d j l v := by
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ((H.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ha (norm_nonneg _))) 2) ?_
    rw [mul_pow]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (cost_lower π hw W j l v)
    exact le_trans (le_mul_of_one_le_right (sq_nonneg _) (le_add_of_nonneg_left (by positivity)))
      ((le_add_of_nonneg_right (show 0 ≤ ((l:ℝ)+1)^3/N by positivity)).trans (level_parts W j l).2)
  rw [sub_apply,smul_apply]
  have hm := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le ((2:ℂ) • T v) (H v)) 2
  rw [norm_smul,Complex.norm_ofNat] at hm
  linarith only [hm,hT,hx,sq_nonneg (2*‖T v‖-‖H v‖)]

theorem odd_bound (hw : Regular W) (hv : jz N v = (spin N l:ℂ) • v)
    (hk : ∀ y, expval (links π) y ≤ d*expval K y) (j : ℕ)
    (ht : T = odd W ∨ T = star (odd W)) :
    ‖T v‖^2 ≤ 66*cost W K d j l v := by
  have he := odd_mass π hw hv hk j
  rcases ht with rfl|rfl
  · exact two_error π hk _ _ ((charge_remove (ℓ:=(l:ℝ)) hw hv).trans
      ((le_add_of_nonneg_right (by positivity)).trans he)) (extra_norm W 0)
  rw [odd,star_sub _ (extra W 0),star_smul _ (removeZ W),star_ofNat]
  exact two_error π hk _ _ ((charge_create (ℓ:=(l:ℝ)) hw hv).trans he)
    (by rw [star_norm]; exact extra_norm W 0)

end Angular
end Squeezing.WeakAxis
