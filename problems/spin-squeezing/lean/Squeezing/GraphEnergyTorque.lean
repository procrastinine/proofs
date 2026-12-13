module

public import Squeezing.GraphEnergyCoercive
public import Squeezing.GraphSpinBand
public import Squeezing.VelocityStationary

@[expose] public section

/-!
# Bandwidth, symmetry and charge conservation

The map from a spatial matrix to a same-axis interaction preserves
Hermiticity for real coefficients. Its image has bandwidth two in
spin deficit, as does its commutator with any collective spin.
-/

noncomputable section
namespace Squeezing.GraphEnergy
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open scoped InnerProductSpace

open TowerIdentity GraphSpin Conjecture
open Complex (I)

variable {N : ℕ} {A : Single} {D E : Op N}

def torque (D E : Op N) := I • comm D E

theorem component_band (A : Single) (T : Mat N) : Band 2 (component A T) := by
  have hs (i : Fin N) : Band 1 (site A i) := (Band.localOp A i).scalar _
  exact Band.sum _ _ fun i _ => Band.sum _ _ fun j _ =>
    ((hs i).mul (hs j)).scalar (T i j:ℂ)

theorem V_band (x y z : Mat N) : Band 2 (V x y z) :=
  ((component_band X x).add (component_band Y y)).add (component_band Z z)

theorem torque_band (hD : Commute (casimir N) D) (hE : Band 2 E) : Band 2 (torque D E) := by
  have hd := Band.invariant hD
  exact ((hd.mul hE).sub (hE.mul hd)).scalar I

theorem star_sum_op {ι : Type*} [Fintype ι] (f : ι → Op N) :
    star (∑ i, f i) = ∑ i, star (f i) := star_sum Finset.univ f

theorem component_star (h : Axis A) (T : Mat N) :
    star (component A T) = component A T := by
  simp only [component,star_sum_op]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [star_smul (T i j:ℂ) (site A i * site A j),star_mul (site A i) (site A j),
    h.site_star,h.site_star,(parallel A i j).eq,Complex.star_def,Complex.conj_ofReal]

theorem V_symmetric (x y z : Mat N) : (V x y z).toLinearMap.IsSymmetric := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
  change star (V x y z) = _
  rw [V,star_add (component X x+component Y y) (component Z z),
    star_add (component X x) (component Y y),component_star x_axis,
    component_star y_axis,component_star z_axis]

theorem torque_symmetric (hD : D.toLinearMap.IsSymmetric) (hE : E.toLinearMap.IsSymmetric) :
    (torque D E).toLinearMap.IsSymmetric := Velocity.derivative_hermitian hD hE 1

theorem spin_invariant (N : ℕ) :
    Commute (casimir N) (jx N) ∧ Commute (casimir N) (jy N) ∧ Commute (casimir N) (jz N) := by
  obtain ⟨a,b,c⟩ := spin_algebra N
  exact Protection.spin_casimir _ _ _ a b c

def ad (D : Op N) : Op N →ₗ[ℂ] Op N where
  toFun E := D*E-E*D
  map_add' E F := by rw [mul_add,add_mul,add_sub_add_comm]
  map_smul' z E := by
    change D*(z • E)-(z • E)*D = z • (D*E-E*D)
    rw [GibbsSymmetry.mul_scalar,GibbsSymmetry.scalar_mul,GibbsSymmetry.scalar_sub]

theorem ad_eq (D E : Op N) : ad D E = D*E-E*D := rfl

theorem ad_mul (D A B : Op N) : ad D (A*B) = ad D A*B+A*ad D B := by
  simp only [ad_eq,sub_mul,mul_sub,mul_assoc]
  abel

theorem site_relations (i : Fin N) :
    GraphSpin.Vector (jx N) (jy N) (jz N) (site X i) (site Y i) (site Z i) := by
  have h := GraphSpin.site_vector i
  constructor <;> simp only [site,GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,
    ←GibbsSymmetry.scalar_sub,show jy N = transverse N 1 0 from rfl,h.xx,h.xy,h.xz,
    h.yy,h.yz,h.yx,h.zz,h.zx,h.zy] <;> module

theorem plane_fixed (i j : Fin N) :
    ad (jz N) (site X i*site X j) + ad (jz N) (site Y i*site Y j) = 0 := by
  rw [ad_mul,ad_mul]
  simp only [ad_eq,(site_relations i).zx,(site_relations j).zx,(site_relations i).zy,
    (site_relations j).zy]
  rw [neg_mul (I • site X i) (site Y j),mul_neg (site Y i) (I • site X j)]
  simp only [GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar]
  module

theorem longitudinal_fixed (i j : Fin N) : ad (jz N) (site Z i*site Z j) = 0 := by
  rw [ad_mul,ad_eq,ad_eq,(site_relations i).zz,(site_relations j).zz,zero_mul,mul_zero,
    zero_add]

theorem V_charge (x z : Mat N) : Commute (V x x z) (jz N) := by
  have he : ad (jz N) (V x x z) = 0 := by
    simp only [V,component,map_add,map_sum,map_smul,longitudinal_fixed,
      ←Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    rw [eq_neg_of_add_eq_zero_left (plane_fixed i j)]
    module
  exact (show Commute (jz N) (V x x z) from sub_eq_zero.mp he).symm

end Squeezing.GraphEnergy
