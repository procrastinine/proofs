module

public import Kpz.Profile.WaveSquareJoinedProjection
public import Kpz.Profile.WaveSquareBalance

/-!
# The two linear multipliers

At the centre of the disk the two directions give the forward and
backward shifts plus the identity. One preserves the Hardy space and
the other its orthogonal complement. Both commute with the common
matrix symbol before taking the colour trace.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix.Norms.Operator ComplexConjugate InnerProductSpace

namespace Kpz.Profile.UniformColour.Certificate.Square.Circle

open Disk Schur Square.Cauchy Symbol

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def direction (e : Bool) : Symbol := 1 + fourier (if e then -1 else 1)

def multiplierAt (e : Bool) := multiplier (direction e)

lemma direction_pos (x : Point) : direction false x = 1 + mode 1 x := rfl

lemma direction_neg (x : Point) : direction true x = 1 + (mode 1 x)⁻¹ := by
  change 1 + fourier (-1) x = _
  rw [fourier_neg]
  exact congrArg (fun y : ℂ => 1+y) (inv_mode 1 x)

lemma affine_coordinate (e : Bool) (x : Point) :
    coordinate e x = if e then direction e x else -direction e x := by
  cases e
  · simp [coordinate,near,direction_pos,sub_eq_add_neg,add_comm]
  simp [coordinate,far,direction_neg]

lemma direction_norm (e : Bool) (x : Point) : ‖direction e x‖ ≤ 2 := by
  let j : ℤ := if e then -1 else 1
  change ‖(1:ℂ) + mode j x‖ ≤ 2
  exact (norm_add_le _ _).trans (by rw [active_norm,norm_one]; norm_num)

lemma coordinate_norm (e : Bool) (x : Point) : ‖coordinate e x‖ ≤ 2 := by
  rw [affine_coordinate]
  split
  · exact direction_norm _ _
  rw [norm_neg]
  exact direction_norm _ _

lemma multiplierAt_norm (e : Bool) : ‖multiplierAt e‖ ≤ 2 :=
  (multiplier_norm _).trans ((ContinuousMap.norm_le_of_nonempty _).mpr (direction_norm e))

variable {Z K₀ : Op Space} {n : ℕ} {A : Disk.Table n}

lemma multiplierAt_first (hz : ∀ i : ℤ, Z (basis i) = basis (i+1)) :
    multiplierAt false = affine 1 Z := by
  have he : multiplier (fourier 1) = Z := ext_basis fun i => (Symbol.shift i).trans (hz i).symm
  rw [multiplierAt,direction,map_add,map_one,affine,one_smul]
  exact congrArg (fun f => 1+f) he

lemma multiplierAt_second (hz : ∀ i : ℤ, Z (basis i) = basis (i+1)) :
    multiplierAt true = affine 1 (star Z) := by
  have he : multiplier (fourier (-1)) = star Z := by
    apply ext_basis
    intro i
    rw [mode_basis,apply_toLp]
    have h : fourier (-1) * fourier i = (fourier (i-1) : Symbol) := by
      ext x
      rw [ContinuousMap.mul_apply,sub_eq_add_neg,fourier_add,mul_comm]
    rw [h,← mode_basis,← mode_basis]
    apply basis.repr.injective
    apply lp.ext
    funext j
    rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,
      ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,hz,
      orthonormal_iff_ite.mp basis.orthonormal,orthonormal_iff_ite.mp basis.orthonormal]
    split_ifs <;> first | rfl | omega
  rw [multiplierAt,direction,map_add,map_one,affine,one_smul]
  exact congrArg (fun f => 1+f) he

lemma scalar_symbol (a : Symbol) (F : Symbol.Table n) :
    applyMatrix F * block n (multiplier a) = block n (multiplier a) * applyMatrix F := by
  ext i j : 1
  rw [block_right,block_left,applyMatrix_apply,← map_mul,← map_mul,mul_comm]

lemma rotor_condition (hk : ∀ i : ℤ, K₀ (basis i) = if 0 ≤ i then basis i else -(basis i))
    (ha : A.Factorization) (e : Bool) :
    if e then Outside (rotor K₀ A) (block n (multiplierAt e))
    else Inside (rotor K₀ A) (block n (multiplierAt e)) := by
  have hc (e : Bool) : ↑(loopUnit A) * block n (multiplierAt e) * ↑(loopUnit A)⁻¹ =
      block n (multiplierAt e) := by
    rw [loopUnit_val ha,multiplierAt,scalar_symbol,← loopUnit_val ha,mul_assoc,Units.mul_inv,mul_one]
  have h₀ : Inside (hardy K₀) (multiplierAt false) :=
    inside_multiplier hk (g:=fun z => 1+z) (by fun_prop) direction_pos
  have h₁ : Outside (hardy K₀) (multiplierAt true) :=
    outside_multiplier hk (g:=fun z => 1+z) (by fun_prop) direction_neg
  unfold Inside at h₀
  unfold Outside at h₁
  cases e
  · change Inside _ _
    unfold Inside rotor
    rw [complement]
    have h := compress (1-block n (hardy K₀)) (loopUnit A) (loopUnit A)
      (block n (multiplierAt false))
    rw [sub_sub_cancel] at h
    rw [h,hc,← map_one (block n : Op Space →+* _),← map_sub,← map_mul,← map_mul,
      h₀,map_zero,mul_zero,zero_mul]
  change Outside _ _
  unfold Outside rotor
  rw [complement,compress,hc,← map_one (block n : Op Space →+* _),← map_sub,← map_mul,← map_mul,
    h₁,map_zero,mul_zero,zero_mul]

end Kpz.Profile.UniformColour.Certificate.Square.Circle
