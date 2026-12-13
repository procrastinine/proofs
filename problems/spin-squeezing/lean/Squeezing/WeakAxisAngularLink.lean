module

public import Squeezing.WeakAxisAngularTransition
public import Squeezing.WeakAxisPairsFilterStep

@[expose] public section

/-!
# One unit of charge transfer with a cutoff in total spin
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

variable (s : Ladders N)
variable {u b' : ℕ}


open Pairs.Filter (weightAt window profile weight_le weight_nn weight_zero weight_step
  window_P outside_step component_norm cutoff)
open GraphDynamics


def front (s : Ladders N) (W : Mat N) (u z : ℕ) :=
  (N:ℂ) • (component Z W * shift s u z - shift s u z * component Z W)

theorem front_read (W : Mat N) (j k l : ℕ) (hu : adjacent j u b') (v : Space N) :
    ‖(P N k * front s W u b' * P N l) v‖ ≤
        ‖change s (component Z W) j k l (star (s.U b') v)‖ := by
  have ht : P N k * front s W u b' * P N l = s.U u *
      ((N:ℂ) • (record s (component Z W) u k l - record s (component Z W) b' k l)) *
          star (s.U b') := by
    simp only [front,mul_scalar,scalar_mul,mul_sub,sub_mul,
      read_left s (axial_charge W),read_right s (axial_charge W)]
  rw [ht,mul_apply_eq_comp,mul_apply_eq_comp]
  refine (((s.U u).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (s.U_norm u))).trans ?_
  rcases hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact le_rfl
  rw [change,smul_apply,smul_apply,sub_apply,sub_apply,norm_smul,norm_smul,norm_sub_rev]
  
theorem front_norm (hw : Regular W) (u b' : ℕ) :
    ‖front s W u b'‖ ≤ (N:ℝ)^2 := by
  have h₁ := (norm_mul_le (component Z W) (shift s u b')).trans
    (mul_le_of_le_one_right (norm_nonneg _) (shift_norm s _ _))
  have h₂ := (norm_mul_le (shift s u b') (component Z W)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (shift_norm s _ _))
  rw [front,norm_smul,Complex.norm_natCast,sq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (norm_sub_le _ _).trans (by linarith [component_norm hw,norm_nonneg (component Z W)])

theorem edge_price (hn : 0 < N) (hl : l ≤ k+2) (hk : k ≤ l+2)
    (he : N < 4*k ∨ N < 4*l) :
    (weightAt N l * (N:ℝ)^2)^2 ≤ 16^2*24^3*(((l:ℝ)+1)^3/N) := by
  have hz {p : ℕ} (h : N < 4*p) : weightAt N p = 0 := by
    apply weight_zero hn
    have hh : (N:ℝ) < 4*p := by exact_mod_cast h
    linarith
  rcases he with h|h
  · have ht := weight_step hn hl hk
    rw [hz h,sub_zero,abs_of_nonneg (weight_nn N l)] at ht
    have hp := pow_le_pow_left₀ (weight_nn N l) ht 2
    rw [mul_pow,div_pow] at hp
    have hn' : (0:ℝ) < N := by positivity
    field_simp at hp ⊢
    linarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ (N:ℝ)^3 by positivity),
      outside_step N l]
  rw [hz h,zero_mul]
  simp
  positivity

theorem front_bound (hw : Regular W) (hW : W.IsSymm) (hn : 16 ≤ N) (hK : Rotational K)
    (hcost : ∀ y, expval (links π) y ≤ d*expval K y)
    (h₁ : k ≤ l+2) (h₂ : l ≤ k+2) (hj : central N j) (hu : adjacent j u b')
    (hc : C N b' v = v) (hp : P N l v = v) :
    ‖P N k ((front s W u b' * Pairs.Filter.window N) v)‖^2 ≤
      2^34 * cost W K d j l v := by
  have he : Pairs.Filter.window N v = (weightAt N l:ℂ) • v := weight_fixes _ hp
  rw [mul_apply_eq_comp,he,map_smul,map_smul,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (weight_nn N l)]
  by_cases ht : N < 4*k ∨ N < 4*l
  · have hb := (P_norm N k _).trans (((front s W u b').le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (front_norm s hw u b') (norm_nonneg _)))
    have hd := mul_le_mul_of_nonneg_left hb (weight_nn N l)
    rw [←mul_assoc] at hd
    refine (pow_le_pow_left₀ (mul_nonneg (weight_nn _ _) (norm_nonneg _)) hd 2).trans ?_
    rw [mul_pow]
    have hl : ((l:ℝ)+1)^3/N ≤ levelCost W j l :=
      le_add_of_nonneg_left (by positivity)
    have ha := mul_le_mul_of_nonneg_right (edge_price (by omega) h₂ h₁ ht) (sq_nonneg ‖v‖)
    linarith only [ha,mul_le_mul_of_nonneg_right hl (sq_nonneg ‖v‖),
      cost_lower π hcost W j l v,cost_nn π hcost W j l v]
  have hsub := front_read s W j k l hu v
  rw [mul_apply_eq_comp,hp,mul_apply_eq_comp] at hsub
  have hi : b'=j ∨ b'=j+1 := hu.imp And.right And.right
  refine le_trans (pow_le_pow_left₀ (mul_nonneg (weight_nn _ _) (norm_nonneg _))
    ((mul_le_of_le_one_left (norm_nonneg _) (weight_le N l)).trans hsub) 2) ?_
  exact input_step π s hw hW hn hK hcost (by omega) (by omega) h₁ h₂ hj hc hp hi

end Angular
end Squeezing.WeakAxis
