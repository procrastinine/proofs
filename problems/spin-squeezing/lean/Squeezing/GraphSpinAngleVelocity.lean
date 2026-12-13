module

public import Squeezing.GraphSpinAngleShift

@[expose] public section

/-!
# A bound on both orientations of a step, including a spin cutoff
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

def frequency (p : Parameters) (W : Mat N) (r : ℝ) (j : ℕ) :=
  9 * blockScale p * localError W r j / ((N:ℝ)*r^2)

theorem frequency_nonneg (p : Parameters) (W : Mat N) (hr : 0 ≤ r) (j : ℕ) :
    0 ≤ frequency p W r j := by
  have := blockScale_pos p
  have := localError_nonneg W hr j
  unfold frequency
  positivity

theorem enlarge (hn : 0 < N) (hr : 1 ≤ r) (hc : 0 ≤ c) (hk : k ≤ l+2) (u : ℝ)
    (hu : N*u ≤ c*(1+(k:ℝ)/r)^2) :
    u ≤ 9*c / ((N:ℝ)*r^2) * ((l:ℝ)+r)^2 := by
  have hr' : 0 < r := by linarith
  have hk' : (k:ℝ) ≤ l+2 := by exact_mod_cast hk
  have hs : ((k:ℝ)+r)^2 ≤ (3*((l:ℝ)+r))^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) l]) 2
  have he : 1 + (k:ℝ)/r = (k+r)/r := by field_simp; ring
  rw [he,div_pow,←mul_div_assoc,le_div_iff₀ (by positivity : 0 < r^2)] at hu
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < (N:ℝ)*r^2)]
  linarith only [hu,mul_le_mul_of_nonneg_left hs hc]

theorem swap_record (h : T.toLinearMap.IsSymmetric) (j k l : ℕ) :
    star (record s T j k l) = record s T j l k := by
  have ht : star T = T := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr h
  rw [record,record,star_mul,star_mul,star_star,ht,mul_assoc]

theorem increment_all (h : Admissible p K x z) (hn : 16 ≤ N)
    (hk : 4*k ≤ N) (hl : 4*l ≤ N) (hkl : k ≤ l+2) (hlk : l ≤ k+2) (hj : central N j) :
    ‖record s g (j+1) k l - record s g j k l‖ ≤
      frequency p (z-x) r₀ j * ((l:ℝ)+r₀)^2 := by
  have hc := mul_nonneg (blockScale_pos p).le
    (localError_nonneg (z-x) (cost_pos x x z).le j)
  rw [frequency,mul_assoc (9:ℝ)]
  rcases le_total k l with h₁|h₁
  · exact enlarge h.size (cost_one _ _ _) hc (by omega) _
      (increment_ordered s h hn hl h₁ hlk hj)
  rw [←star_norm,RotationSpectrum.Radius.star_minus,swap_record s h.controlled.symm,swap_record s h.controlled.symm]
  exact enlarge h.size (cost_one _ _ _) hc hkl _ (increment_ordered s h hn hk h₁ hkl hj)

variable {m : ℕ}

theorem block_cut (T : Op N) (m k l : ℕ) :
    P N k*restrict T m*P N l = if k ≤ m ∧ l ≤ m then P N k*T*P N l else 0 := by
  have h (u : Space N) : cut N m (P N l u) = if l ≤ m then P N l u else 0 := by
    rw [cut,weight_P]
    split <;> simp
  split
  · rename_i he
    apply ContinuousLinearMap.ext
    intro u
    simp only [mul_apply_eq_comp,restrict_apply,cut_P,h,he.left,he.right,ite_true]
  rename_i he
  apply ContinuousLinearMap.ext
  intro u
  simp only [mul_apply_eq_comp,restrict_apply,cut_P,h]
  by_cases hk : k ≤ m
  · simp [hk,show ¬l ≤ m by omega]
  simp [hk]

theorem record_cut (T : Op N) (m j k l : ℕ) :
    record s (restrict T m) j k l = if k ≤ m ∧ l ≤ m then record s T j k l else 0 := by
  rw [read_block,block_cut]
  split
  · exact (read_block ..).symm
  rw [mul_zero,zero_mul]

theorem increment_cut (h : Admissible p K x z) (hn : 16 ≤ N) (hm : 4*m ≤ N)
    (hkl : k ≤ l+2) (hlk : l ≤ k+2) (hj : central N j) :
    ‖record s (restrict g m) (j+1) k l - record s (restrict g m) j k l‖ ≤
      frequency p (z-x) r₀ j * ((l:ℝ)+r₀)^2 := by
  rw [record_cut,record_cut]
  split
  · exact increment_all s h hn (by omega) (by omega) hkl hlk hj
  rw [sub_self,norm_zero]
  exact mul_nonneg (frequency_nonneg _ _ (cost_pos _ _ _).le _) (sq_nonneg _)

end Squeezing.GraphSpin.Angle
