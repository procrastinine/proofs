module

public import Kpz.Profile.WaveSchurModes

/-!
# The differential equation for the first Fourier vector
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology
open ContinuousLinearMap
open scoped lp InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Schur.HalfLine

open UniformColour.Certificate.Square.Circle

attribute [local instance] nontrivial_space

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

open Axis

variable {b : ℝ → ℕ → ℝ} (h : ScalarFlow b) {x : ℝ}


def field (Z : Op Space) := (-1/2:ℝ) • (Z*Z+star Z*star Z)

include h

lemma field_ground (f : Functions) :
    field (motion b 0) (embed f) = embed (cosine*f) := by
  simp only [field,smul_apply,_root_.add_apply,mul_apply_eq_comp,mode_shift h,mode_back h]
  rw [cosine,smul_mul_assoc,add_mul,mul_assoc,mul_assoc,ContinuousLinearMap.map_smul_of_tower,
    map_add]

lemma intertwine (hx : 0 ≤ x) : W b x * motion b x = motion b 0 * W b x := by
  rw [← move_shift h hx,← mul_assoc,← mul_assoc,Unitary.mul_star_self_of_mem (unitary_W h hx),
    one_mul]

lemma intertwine_star (hx : 0 ≤ x) :
    W b x * star (motion b x) = star (motion b 0) * W b x := by
  have he : star (W b x) * star (motion b 0) * W b x = star (motion b x) := by
    rw [← move_shift h hx,star_mul,star_mul,star_star,mul_assoc]
  rw [← he,← mul_assoc,← mul_assoc,Unitary.mul_star_self_of_mem (unitary_W h hx),one_mul]

lemma intertwine_field (hx : 0 ≤ x) :
    W b x * field (motion b x) = field (motion b 0) * W b x := by
  rw [field,field,mul_smul_comm,smul_mul_assoc,mul_add,add_mul]
  simp only [← mul_assoc,intertwine h hx,intertwine_star h hx]
  simp only [mul_assoc,intertwine h hx,intertwine_star h hx]

lemma first_turn (hx : 0 ≤ x) :
    turn b x (basis 0) = -b x 1 • basis 0 + field (motion b x) (basis 0) := by
  rw [show basis 0 = split.axis 0 (std 0) from (mode_pos 0).symm,
    field,motion,← map_star,← map_mul,← map_mul,← map_add,
    shift_star (b_diag h hx).self (c_diag h hx).self, turn]
  simp [smul_apply,split.block_axis,rotation,mixed,shift,
    u_std h hx,u_zero,b_diag h hx _,c_diag h hx _,h.boundary x hx,
    ContinuousLinearMap.map_smul_of_tower,mul_apply_eq_comp]
  module

lemma first_deriv (hx : 0 ≤ x) : HasDerivWithinAt (fun t => W b t (basis 0))
    (-b x 1 • W b x (basis 0) + field (motion b 0) (W b x (basis 0))) (Ici 0) x := by
  refine (strong (W_deriv h hx).hasDerivWithinAt (basis 0)).congr_deriv ?_
  rw [mul_apply_eq_comp,first_turn h hx,map_add,ContinuousLinearMap.map_smul_of_tower,
    ← mul_apply_eq_comp,intertwine_field h hx,mul_apply_eq_comp]

lemma ground_space_deriv (hx : 0 ≤ x) : HasDerivWithinAt (fun t => embed (ground b t))
    (-b x 1 • embed (ground b x) + field (motion b 0) (embed (ground b x))) (Ici 0) x := by
  rw [field_ground h,← ContinuousLinearMap.map_smul_of_tower,← map_add]
  exact ((embed.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x
    (ground_deriv h hx)).hasDerivWithinAt

end Kpz.Profile.Schur.HalfLine
