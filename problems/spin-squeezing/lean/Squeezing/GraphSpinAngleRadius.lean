module

public import Squeezing.GraphSpinAngleFactor
public import Squeezing.GraphSpinAngleTransport

@[expose] public section

/-!
# Comparing the physical matrix element with a spin-length factor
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

def radial (N : ℕ) := weight N (factor N)

def height (N j l : ℕ) := step (spin N l) (chargeAt N j)

def matrixElement (N j : ℕ) := weight N (height N j)

theorem radial_eq (N : ℕ) : radial N = 1 - (slope N:ℂ) • loss N := by
  apply ContinuousLinearMap.ext
  intro x
  apply GraphDynamics.P_ext
  intro l
  rw [radial,P_weight,sub_apply,one_apply_eq_self,smul_apply,map_sub,map_smul,loss,P_weight,
    factor,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_mul,sub_smul,one_smul,smul_smul]

theorem radial_norm (y : Space N) : ‖radial N y‖ ≤ ‖y‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [radial,norm_weight,moment,←resolution y]
  refine Finset.sum_le_sum fun l hl => mul_le_of_le_one_left (sq_nonneg _) ?_
  simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _)
    (factor_range N l (Nat.le_of_lt_succ (Finset.mem_range.mp hl))).1 2

theorem radial_error (y : Space N) :
    ‖radial N y-y‖ = slope N * ‖loss N y‖ := by
  rw [radial_eq,sub_apply,one_apply_eq_self,sub_right_comm,sub_self,zero_sub,norm_neg,
    smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (slope_pos N)]

theorem height_error (hn : 16 ≤ N) (hm : 4*m ≤ N)
    (hj : central N j) (hy : Below m y) :
    ‖matrixElement N j y - (height N j 0:ℂ) • radial N y‖ ≤
      32*(1+|chargeAt N j|)/N * ‖loss N y‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [←resolution,mul_pow,loss,norm_weight,moment,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l _
  rw [map_sub,map_smul,matrixElement,P_weight,radial,P_weight,smul_smul,←sub_smul,
    ←Complex.ofReal_mul,←Complex.ofReal_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,←mul_assoc,←mul_pow _ (l:ℝ)]
  rcases le_or_gt l m with hl|hl
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [mul_comm (height N j 0)]
    exact radial_step hn (by omega) hj
  rw [hy l hl,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,mul_zero]

theorem height_zero (j : ℕ) (hy : Below 0 y) :
    matrixElement N j y = (height N j 0:ℂ) • y := by
  apply GraphDynamics.P_ext
  intro l
  rw [map_smul,matrixElement,P_weight]
  by_cases hl : l = 0
  · rw [hl]
  rw [hy _ (by omega),smul_zero,smul_zero]

theorem map_on (j l : ℕ) :
    mapTo s j l * star (s.U j) = P N l * C N j := by
  rw [mapTo,←(s.commutes j l).eq,mul_assoc,s.onto]

structure Step (T : Op N) (j u v : ℕ) : Prop where
  edge : adjacent j u v
  apply : ∀ l, l ≤ N → T * mapTo s v l = (height N j l:ℂ) • mapTo s u l

theorem Step.up (hn : 0 < N) (j : ℕ) : Step s (raising N) j (j+1) j :=
  ⟨Or.inl ⟨rfl,rfl⟩,fun _ hl => raise_map s hn j hl⟩

theorem Step.down (hn : 0 < N) (j : ℕ) : Step s (star (raising N)) j j (j+1) :=
  ⟨Or.inr ⟨rfl,rfl⟩,fun _ hl => lower_map s hn j hl⟩

theorem Step.read (h : Step s T j u v) (hy : C N v y = y) :
    T y = matrixElement N j (shift s u v y) := by
  have he (l : ℕ) (hl : l ≤ N) : T (P N l y) = (height N j l:ℂ) • P N l (shift s u v y) := by
    have ha := congrArg (fun X : Op N => X * star (s.U v)) (h.apply l hl)
    change T*mapTo s v l*star (s.U v) = ((height N j l:ℂ) • mapTo s u l)*star (s.U v) at ha
    rw [mul_assoc,map_on,scalar_mul,mapTo,←(s.commutes u l).eq,mul_assoc (P N l),←shift] at ha
    conv_lhs => rw [←hy,←mul_apply_eq_comp,←mul_apply_eq_comp,mul_assoc,ha]
    rfl
  conv_lhs => rw [←P_expand y,map_sum]
  rw [matrixElement,weight,sum_apply]
  exact Finset.sum_congr rfl (fun l hl => he l (Nat.le_of_lt_succ (Finset.mem_range.mp hl)))

theorem shift_below (u v : ℕ) (hy : Below m y) : Below m (shift s u v y) := by
  intro l hl
  rw [←mul_apply_eq_comp,(P_shift s u v l).eq,mul_apply_eq_comp,hy _ hl,map_zero]

theorem shift_loss (u v : ℕ) (y : Space N) :
    ‖loss N (shift s u v y)‖ ≤ ‖loss N y‖ := by
  have he : loss N (shift s u v y) = shift s u v (loss N y) := by
    apply GraphDynamics.P_ext
    intro l
    rw [loss,P_weight,←mul_apply_eq_comp,(P_shift s u v l).eq,mul_apply_eq_comp,
      ←mul_apply_eq_comp (P N l) (shift s u v),(P_shift s u v l).eq,mul_apply_eq_comp,
      P_weight,map_smul]
  rw [he]
  exact ((shift s u v).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (shift_norm s u v))

end Squeezing.GraphSpin.Angle
