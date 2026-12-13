module

public import Squeezing.GraphSpin
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# The vector selection rule in an arbitrary operator algebra

Let X,Y,Z generate spin rotations and let U,V,W transform as a
vector. Between two distinct Casimir eigenvalues, contraction with
the spin generators vanishes. A second application of the Casimir
commutator leaves a quadratic equation for their difference. Its
roots permit only adjacent spins.
-/

noncomputable section
namespace Squeezing.GraphSpin
open Complex (I)

variable {A : Type*} [Ring A] [Algebra ℂ A]

structure Vector (X Y Z U V W : A) : Prop where
  xx : X*U-U*X = 0
  xy : X*V-V*X = I • W
  xz : X*W-W*X = -(I • V)
  yy : Y*V-V*Y = 0
  yz : Y*W-W*Y = I • U
  yx : Y*U-U*Y = -(I • W)
  zz : Z*W-W*Z = 0
  zx : Z*U-U*Z = I • V
  zy : Z*V-V*Z = -(I • U)

namespace Vector

variable {X Y Z U V W L R : A} {a b : ℂ}

theorem cycle (h : Vector X Y Z U V W) : Vector Y Z X V W U :=
  ⟨h.yy,h.yz,h.yx,h.zz,h.zx,h.zy,h.xx,h.xy,h.xz⟩

omit [Algebra ℂ A] in
private theorem restrict_eq {B : A} (hl : Commute X L) (hr : Commute X R)
    (h : X*U-U*X = B) :
    X*(L*U*R)-(L*U*R)*X = L*B*R := by
  rw [← h,mul_sub,sub_mul]
  simp only [←mul_assoc,hl.eq]
  rw [mul_assoc _ R X,←hr.eq,←mul_assoc]

theorem restrict (h : Vector X Y Z U V W)
    (lx : Commute X L) (ly : Commute Y L) (lz : Commute Z L)
    (rx : Commute X R) (ry : Commute Y R) (rz : Commute Z R) :
    Vector X Y Z (L*U*R) (L*V*R) (L*W*R) := by
  constructor
  · rw [restrict_eq lx rx h.xx,mul_zero,zero_mul]
  · rw [restrict_eq lx rx h.xy,mul_smul_comm,smul_mul_assoc]
  · rw [restrict_eq lx rx h.xz,mul_neg,neg_mul,mul_smul_comm,smul_mul_assoc]
  · rw [restrict_eq ly ry h.yy,mul_zero,zero_mul]
  · rw [restrict_eq ly ry h.yz,mul_smul_comm,smul_mul_assoc]
  · rw [restrict_eq ly ry h.yx,mul_neg,neg_mul,mul_smul_comm,smul_mul_assoc]
  · rw [restrict_eq lz rz h.zz,mul_zero,zero_mul]
  · rw [restrict_eq lz rz h.zx,mul_smul_comm,smul_mul_assoc]
  · rw [restrict_eq lz rz h.zy,mul_neg,neg_mul,mul_smul_comm,smul_mul_assoc]

theorem casimir_bracket (h : Vector X Y Z U V W) :
    (X^2+Y^2+Z^2)*U-U*(X^2+Y^2+Z^2) = (2:ℂ) • (U + I • (V*Z-W*Y)) := by
  calc
    _ = X*(X*U-U*X)+(X*U-U*X)*X + Y*(Y*U-U*Y)+(Y*U-U*Y)*Y +
        Z*(Z*U-U*Z)+(Z*U-U*Z)*Z := by noncomm_ring
    _ = _ := by
      rw [h.xx,h.yx,h.zx]
      simp only [mul_zero,zero_mul,zero_add,mul_neg,neg_mul,mul_smul_comm,smul_mul_assoc]
      rw [sub_eq_iff_eq_add.mp h.yz,sub_eq_iff_eq_add.mp h.zy]
      simp only [smul_add,smul_neg,smul_smul,Complex.I_mul_I]
      module

theorem equation (h : Vector X Y Z U V W)
    (hl : (X^2+Y^2+Z^2)*U = a • U) (hr : U*(X^2+Y^2+Z^2) = b • U) :
    ((a-b)/2-1) • U = I • (V*Z-W*Y) := by
  have he := h.casimir_bracket
  rw [hl,hr] at he
  calc
    _ = (1/2:ℂ) • (a • U-b • U)-U := by module
    _ = _ := by rw [he]; module

theorem eliminates {μ : ℂ}
    (xy : X*Y-Y*X = I • Z) (yz : Y*Z-Z*Y = I • X) (zx : Z*X-X*Z = I • Y)
    (hu : μ • U = I • (V*Z-W*Y))
    (hv : μ • V = I • (W*X-U*Z))
    (hw : μ • W = I • (U*Y-V*X))
    (hr : U*(X^2+Y^2+Z^2) = b • U)
    (hμ : μ+1 ≠ 0) (hb : μ*(μ+1)-b ≠ 0) : U = 0 := by
  have hdot : U*X+V*Y+W*Z = 0 := by
    have ht : μ • (U*X+V*Y+W*Z) = -(U*X+V*Y+W*Z) := by
      calc
        _ = (μ • U)*X+(μ • V)*Y+(μ • W)*Z := by
          simp only [smul_mul_assoc,smul_add]
        _ = I • (U*(Y*Z-Z*Y)+V*(Z*X-X*Z)+W*(X*Y-Y*X)) := by
          rw [hu,hv,hw,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,←smul_add,←smul_add]
          congr 1
          noncomm_ring
        _ = _ := by
          rw [xy,yz,zx]
          simp only [mul_smul_comm,←smul_add,smul_smul,Complex.I_mul_I,neg_smul,one_smul]
    have hh : (μ+1) • (U*X+V*Y+W*Z) = 0 := by rw [add_smul,ht,one_smul,neg_add_cancel]
    exact (smul_eq_zero.mp hh).resolve_left hμ
  have he : μ • (μ • U) = b • U - μ • U := by
    calc
      _ = I • ((μ • V)*Z-(μ • W)*Y) := by
        rw [hu,smul_comm μ I,smul_sub,smul_mul_assoc,smul_mul_assoc]
      _ = -((W*X-U*Z)*Z-(U*Y-V*X)*Y) := by
        rw [hv,hw,smul_mul_assoc,smul_mul_assoc,←smul_sub,smul_smul,Complex.I_mul_I,
          neg_smul,one_smul]
      _ = U*(X^2+Y^2+Z^2)-(U*X+V*Y+W*Z)*X - (V*(X*Y-Y*X)-W*(Z*X-X*Z)) := by
        noncomm_ring
      _ = _ := by
        rw [hr,hdot,zero_mul,sub_zero,xy,zx,mul_smul_comm,mul_smul_comm,←smul_sub,hu]
  have hh : (μ*(μ+1)-b) • U = 0 := by
    rw [sub_smul,←smul_smul,add_smul,smul_add,he,one_smul]
    abel
  exact (smul_eq_zero.mp hh).resolve_left hb

theorem zero (h : Vector X Y Z U V W)
    (xy : X*Y-Y*X = I • Z) (yz : Y*Z-Z*Y = I • X) (zx : Z*X-X*Z = I • Y)
    (hl : ∀ B ∈ ({U,V,W} : Set A), (X^2+Y^2+Z^2)*B = a • B)
    (hr : ∀ B ∈ ({U,V,W} : Set A), B*(X^2+Y^2+Z^2) = b • B)
    (hμ : (a-b)/2-1+1 ≠ 0) (hb : ((a-b)/2-1)*((a-b)/2-1+1)-b ≠ 0) : U = 0 := by
  have hv := h.cycle.equation (a:=a) (b:=b)
    (by rw [show Y^2+Z^2+X^2=X^2+Y^2+Z^2 by abel]; exact hl V (by simp))
    (by rw [show Y^2+Z^2+X^2=X^2+Y^2+Z^2 by abel]; exact hr V (by simp))
  have hw := h.cycle.cycle.equation (a:=a) (b:=b)
    (by rw [show Z^2+X^2+Y^2=X^2+Y^2+Z^2 by abel]; exact hl W (by simp))
    (by rw [show Z^2+X^2+Y^2=X^2+Y^2+Z^2 by abel]; exact hr W (by simp))
  exact eliminates xy yz zx (h.equation (hl U (by simp)) (hr U (by simp))) hv hw
    (hr U (by simp)) hμ hb

end Vector

end Squeezing.GraphSpin
