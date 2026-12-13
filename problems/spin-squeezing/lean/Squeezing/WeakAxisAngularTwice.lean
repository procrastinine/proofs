module

public import Squeezing.WeakAxisAngularDiagonal
public import Squeezing.WeakAxisAngularRemovals

@[expose] public section

/-!
# Coupling multiplets separated by two units of spin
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
local notation "rise" => ProductEnergy.raising
variable (s : Ladders N)


def topPair (S : ℝ) := step (S+2) (S+1) * step (S+2) S
def peak (s : Ladders N) (T : Op N) (k l : ℕ) :=
  star (mapTo s (N-k) k) * T * mapTo s (N-l) l

theorem peak_two (T : Op N) (hn : 0 < N) (hk : k+2=l) (hl : l ≤ N) :
    peak s (ad (rise N) (ad (rise N) T)) k l =
      (topPair (spin N l):ℂ) • record s T (N-l) k l := by
  have hp : rise N * mapTo s (N-l) l = 0 :=
    ContinuousLinearMap.ext fun v => (peak_input s hn hl v).2
  have h₁ := left_multiply (lower_map s hn (N-l+1) (by omega : k ≤ N))
  have h₂ := left_multiply (lower_map s hn (N-l) (by omega : k ≤ N))
  rw [increment hk,site_next,top_coord hl,Nat.cast_ofNat] at h₁
  rw [increment hk,top_coord hl,Nat.cast_ofNat] at h₂
  have hh (A : Op N) : ad (rise N) A * mapTo s (N-l) l =
      rise N * (A * mapTo s (N-l) l) := by
    rw [ad_eq,sub_mul,mul_assoc,mul_assoc,hp,mul_zero,sub_zero]
  rw [peak,show N-k = N-l+1+1 by omega,mul_assoc,hh,hh,←mul_assoc,h₁,scalar_mul,
    ←mul_assoc,h₂,scalar_mul,←mul_assoc,smul_smul,topPair,Complex.ofReal_mul,record]

theorem peak_pair (hn : 0 < N) (hk : k+2=l) (hl : l ≤ N) (W : Mat N) :
    (topPair (spin N l):ℂ) • record s (quad W) (N-l) k l =
         (6:ℂ) • peak s (twice W) k l := by
  rw [←peak_two s _ hn hk hl,raise_quad,map_smul,double_rise,peak,peak]
  simp only [mul_scalar,scalar_mul,smul_smul]
  norm_num

theorem intensity {S : ℝ} (hs : 4 ≤ S) :
    S^2 ≤ topPair S * shape 2 S S := by
  have hp (x : ℝ) (hx : S ≤ x) : Real.sqrt S ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
  have h₁ : S ≤ topPair S := by
    rw [topPair,step,step]
    exact (Real.mul_self_sqrt (show 0 ≤ S by linarith)).symm.le.trans
      (mul_le_mul (hp _ (by nlinarith)) (hp _ (by nlinarith)) (by positivity) (by positivity))
  have h₂ : S ≤ shape 2 S S := by
    change S ≤ shell S S * shell (S+1) S
    rw [shell,shell]
    exact (Real.mul_self_sqrt (show 0 ≤ S by linarith)).symm.le.trans
      (mul_le_mul (hp _ (by nlinarith)) (hp _ (by nlinarith)) (by positivity) (by positivity))
  rw [sq]
  exact mul_le_mul h₁ h₂ (by linarith) (by linarith)

theorem twice_norm (hw : Regular W) (hn : 0 < N) (hl : l ≤ N) (k : ℕ) :
    ‖peak s (twice W) k l‖ ≤ Real.sqrt (N*l:ℝ) := by
  have he : ‖star (mapTo s (N-k) k)‖ ≤ 1 := by rw [star_norm]; exact map_norm s _ _
  rw [peak,mul_assoc]
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) he).trans ?_)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [mul_apply_eq_comp]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact (twice_sq hw (peak_input s hn hl v).1).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (map_bound s _ _ _) 2) (by positivity))

theorem two_diff (hw : Regular W) (hn : 0 < N) (hk : k+2=l)
    (hs : 4 ≤ spin N l) (h₀ : l ≤ j) (h₁ : j+1 ≤ N-l) (hq : |chargeAt N j| ≤ spin N l/4) :
    spin N l^2 * ‖record s (quad W) (j+1) k l - record s (quad W) j k l‖ ≤
      72 * (1+|chargeAt N j|) * Real.sqrt (N*l:ℝ) := by
  have hl : l ≤ N := by omega
  have he := congrArg norm (peak_pair s hn hk hl W)
  obtain ⟨A,ha,hh,hd⟩ := record_diff s (quad_rank W) hn hk le_rfl hs
  have hp : 0 ≤ topPair (spin N l) := by unfold topPair step; positivity
  rw [norm_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp,
    Complex.norm_ofNat,hh _ (by omega) le_rfl,top_coord hl,
    abs_of_pos (shape_top (by decide : 2 ≤ 2) (by linarith))] at he
  have hx : spin N l^2 * A ≤ 6 * Real.sqrt (N*l:ℝ) := by
    linarith only [he,twice_norm s hw hn hl k,mul_le_mul_of_nonneg_right (intensity hs) ha]
  rw [hd j h₀ h₁]
  have hz := two_steps hs hq
  linarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ 12*(1+|chargeAt N j|) by positivity),
    mul_le_mul_of_nonneg_right hz (mul_nonneg (sq_nonneg (spin N l)) ha)]

end Angular
end Squeezing.WeakAxis
