module

public import Squeezing.GraphSpinAngleConstant

@[expose] public section

/-!
# Norm of the rank-two block at the central charge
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

theorem map_bound (j l : ℕ) (v : Space N) : ‖mapTo s j l v‖ ≤ ‖v‖ :=
  ((mapTo s j l).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (map_norm s j l))

theorem record_size (h : Controlled T r c) (j k l : ℕ) :
    ‖record s T j k l‖ ≤ 10*c*(l+r) := by
  have hr := h.radius
  have hc := h.scale
  have hr' : 0 ≤ r := by linarith
  have hu : ‖star (mapTo s j k)‖ ≤ 1 := by rw [star_norm]; exact map_norm s _ _
  rw [record,mul_assoc]
  refine ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hu)).trans ?_
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  refine (h.action (mapTo s j l v)).trans ?_
  have he : P N l (mapTo s j l v) = mapTo s j l v := DFunLike.congr_fun (map_left s j l) v
  rw [shifted,weight_fixes _ he,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (l:ℝ)+r),mul_assoc (10*c)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (map_bound s _ _ _)
    (by positivity)) (by positivity)

theorem same_size (h : Admissible p K x z) (j k l : ℕ) :
    ‖record s (quad (z-x)) j k l‖ ≤ 240*p.formScale*(l+GraphEnergy.cost x x z) := by
  have hx : Admissible p K x x := ⟨h.size,h.exchange,h.xy,h.xy,h.xyNorm,h.xyNorm⟩
  have hz : Admissible p K z z := ⟨h.size,h.exchange,h.axial,h.axial,h.axialNorm,h.axialNorm⟩
  have h₀ : (4:ℝ)*(l+GraphEnergy.cost x x x)+2*(l+GraphEnergy.cost z z z) ≤
      18*(l+GraphEnergy.cost x x z) := by
    unfold GraphEnergy.cost
    linarith [frob_nonneg x,frob_nonneg z,diag_nonneg x,diag_nonneg z,
      Nat.cast_nonneg (α:=ℝ) l]
  rw [quad_record s K p.J]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_smul,norm_smul,norm_smul,Complex.norm_ofNat,Complex.norm_ofNat,Complex.norm_ofNat]
  linarith only [record_size s hx.controlled j k l,record_size s hz.controlled j k l,
    record_size s h.controlled j k l,mul_le_mul_of_nonneg_left h₀ p.form_pos.le]

end Squeezing.GraphSpin.Angle
