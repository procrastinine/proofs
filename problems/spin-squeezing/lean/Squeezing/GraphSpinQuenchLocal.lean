module

public import Squeezing.GraphSpinAngleRowsModel
public import Squeezing.WeightedTorqueAverage
public import Squeezing.VelocityDynamics

@[expose] public section

/-!
# Equations of motion for independent planar and axial bonds
-/

noncomputable section
namespace Squeezing.GraphSpin.Quench
open ChainOperators GuardHilbert GraphEnergy HybridCasimir SpinTraces OAT
  GraphDynamics Conjecture GibbsSymmetry
open scoped InnerProductSpace
open Finset
open Complex (I)
open Sharp (bilinear)
open WeightedTorque (spin_total)

variable {N : ℕ} {T U D : Mat N} {A B : Single} {i j k : Fin N}

/-- The sign convention is ferromagnetic for positive entries. -/
abbrev pair (T U : Mat N) := Angle.Signed.interaction (0:Op N) T U

structure Bonds (T U : Mat N) : Prop where
  planar : T.IsSymm
  axial : U.IsSymm
  noX : ∀ i, T i i = 0
  noZ : ∀ i, U i i = 0

theorem Bonds.symm (h : Bonds T U) : (T-U).IsSymm := h.planar.sub h.axial

theorem Bonds.hollow (h : Bonds T U) (i : Fin N) : (T-U) i i = 0 := by
  rw [Matrix.sub_apply,h.noX,h.noZ,sub_zero]

theorem pair_symmetric (T U : Mat N) : (pair T U).toLinearMap.IsSymmetric :=
  (MeanField.zero_symm N).sub (MeanField.scalar_symmetric (V_symmetric T T U) (1/2))

theorem pair_charge (T U : Mat N) : Commute (pair T U) (jz N) :=
  (Commute.zero_left _).sub_left (commute_scale (V_charge T U).symm _).symm

def flow (T U : Mat N) : Op N →ₗ[ℂ] Op N := I • ad (pair T U)

theorem flow_eq (T U : Mat N) (F : Op N) : flow T U F = I • ad (pair T U) F := rfl

theorem flow_mul (T U : Mat N) (F G : Op N) :
    flow T U (F*G) = flow T U F*G + F*flow T U G := by
  rw [flow_eq,flow_eq,flow_eq,ad_mul,smul_add,scalar_mul,mul_scalar]

theorem first (T U : Mat N) (F : Op N) :
    deriv (Velocity.translate (pair T U) F) 0 = flow T U F := by
  rw [(Velocity.derivative_at (pair_symmetric T U) F 0).deriv,Velocity.translate_zero]
  rfl

theorem second (T U : Mat N) (F : Op N) :
    iteratedDeriv 2 (Velocity.translate (pair T U) F) 0 = flow T U (flow T U F) := by
  rw [Velocity.iterated (pair_symmetric T U),Velocity.translate_zero]
  rfl

open WeightedTorque (ad_sum_left ad_disjoint ad_bilinear_site ad_scale_left ad_add_left
  bracket)

theorem local_bracket (A B : Single) (i : Fin N) :
    bracket A B i = ad (halfSpin N A) (site B i) := by
  rw [spin_total,ad_sum_left,sum_eq_single i]
  · rfl
  · exact fun j _ hj => ad_disjoint _ _ hj
  simp

theorem local_component (ht : T.IsSymm) (hd : ∀ i, T i i = 0)
    (A B : Single) (i : Fin N) :
    ad (component A T) (site B i) = (2:ℂ) •
      (ad (halfSpin N A) (site B i) * row A (T i)) := by
  change ad (bilinear A A T) (site B i) = _
  rw [ad_bilinear_site ht,hd,Complex.ofReal_zero,zero_smul ℂ (WeightedTorque.remainder A A B i),add_zero,local_bracket]
  module

namespace Bonds
variable (h : Bonds T U)
include h

theorem local_flow (B : Single) (i : Fin N) :
    flow T U (site B i) = -(
      (I • ad (jx N) (site B i)) * row X (T i) +
      (I • ad (jy N) (site B i)) * row Y (T i) +
      (I • ad (jz N) (site B i)) * row Z (U i)) := by
  have he : pair T U = (-(1/2):ℂ) • V T T U := by
    rw [pair,Angle.Signed.interaction,zero_sub,scale_neg]
    push_cast
    rfl
  rw [flow_eq,he,ad_scale_left,V,ad_add_left,ad_add_left,
    local_component h.planar h.noX,local_component h.planar h.noX,
    local_component h.axial h.noZ,←x_halfSpin,←y_halfSpin,←z_halfSpin,
    show transverse N 1 0 = jy N from rfl]
  simp only [scalar_mul]
  module

theorem local_x (i : Fin N) :
    flow T U (site X i) = site Y i * row Z (U i) - site Z i * row Y (T i) := by
  rw [h.local_flow]
  simp only [ad_eq,(site_relations i).xx,(site_relations i).yx,(site_relations i).zx,
    ←scale_neg,Sharp.op_scale_zero,zero_mul,scalar_mul]
  simp only [smul_smul,mul_neg I I,Complex.I_mul_I]
  module

theorem local_y (i : Fin N) :
    flow T U (site Y i) = site Z i * row X (T i) - site X i * row Z (U i) := by
  rw [h.local_flow]
  simp only [ad_eq,(site_relations i).xy,(site_relations i).yy,(site_relations i).zy,
    ←scale_neg,Sharp.op_scale_zero,zero_mul,scalar_mul]
  simp only [smul_smul,mul_neg I I,Complex.I_mul_I]
  module

theorem local_z (i : Fin N) :
    flow T U (site Z i) = site X i * row Y (T i) - site Y i * row X (T i) := by
  rw [h.local_flow]
  simp only [ad_eq,(site_relations i).xz,(site_relations i).yz,(site_relations i).zz,
    ←scale_neg,Sharp.op_scale_zero,zero_mul,scalar_mul]
  simp only [smul_smul,mul_neg I I,Complex.I_mul_I]
  module

end Bonds

end Squeezing.GraphSpin.Quench
