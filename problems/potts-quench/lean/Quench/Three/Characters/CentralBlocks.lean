module

public import Quench.Three.Characters.CentralCorner

/-!
# Separating two intermediate phases with a central coefficient

An inversion acting between the four translation eigenspaces has
three useful matrix sums. A Laurent polynomial of degrees minus
one through one eliminates two intermediate phases. The resulting
relations also work if the cube of the product of inversion and
translation is any central element.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.FourPhase.Central

variable {K R A : Type*} [Field K] [CommRing R] [Algebra K R] [Ring A] [Algebra R A]

local notation "σ" => algebraMap K R

structure Blocks (Q : Phases K) (Z : R) (A : Type*) [Ring A] [Algebra R A] where
  P : Index → A
  B : Index → Index → A
  left : ∀ i j, P i * B i j = B i j
  right : ∀ i j, B i j * P j = B i j
  square : ∀ i j, ∑ a, B i a * B a j = if i = j then P i else 0
  forward : ∀ i j, ∑ a, σ (Q.z a) • (B i a * B a j) =
    (Z * σ ((Q.z i)⁻¹ * (Q.z j)⁻¹)) • B i j
  backward : ∀ i j, Z • ∑ a, σ ((Q.z a)⁻¹) • (B i a * B a j) =
    σ (Q.z i * Q.z j) • B i j

namespace Blocks

variable {Q : Phases K} {Z : R} (D : Blocks Q Z A) {i j k l : Index}

theorem filtered (h : Four i j k l) (a b : Index) :
    (Z * σ (Q.mask k l i)) • (D.B a i * D.B i b) +
    (Z * σ (Q.mask k l j)) • (D.B a j * D.B j b) =
      coeff (Z^2) (Q.z a) (Q.z b) (Q.z k) (Q.z l) • D.B a b -
      (Z * σ (Q.z k+Q.z l)) • (if a = b then D.P a else 0) := by
  have hw : ∑ u, (Z * σ (Q.mask k l u)) • (D.B a u * D.B u b) =
      coeff (Z^2) (Q.z a) (Q.z b) (Q.z k) (Q.z l) • D.B a b -
        (Z * σ (Q.z k+Q.z l)) • (if a = b then D.P a else 0) := by
    have hm (u : Index) : Z * σ (Q.mask k l u) = Z * σ (Q.z u) -
        Z * σ (Q.z k + Q.z l) + σ (Q.z k * Q.z l) * (Z * σ ((Q.z u)⁻¹)) := by
      unfold Phases.mask
      rw [map_add,map_sub,map_mul _ (Q.z k * Q.z l)]
      ring
    simp only [hm,add_smul,sub_smul,mul_smul,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,← Finset.smul_sum,D.square,D.forward,D.backward]
    rw [coeff,map_mul _ (Q.z k * Q.z l)]
    module
  rw [h.sum,(Q.mask_zero k l).1,(Q.mask_zero k l).2,map_zero,mul_zero,zero_smul,
    zero_smul,add_zero,add_zero] at hw
  exact hw

theorem pair (h : Four i j k l) :
    Pair ((Z * σ (Q.mask k l i)) • D.B i i) (D.B i j) (D.B j i)
      (-(Z * σ (Q.mask k l j)) • D.B j j) (D.P i) (D.P j)
      (coeff (Z^2) (Q.z i) (Q.z j) (Q.z k) (Q.z l))
      (coeff (Z^2) (Q.z i) (Q.z i) (Q.z k) (Q.z l))
      (Z^2 * σ (Q.mask k l i * (Q.z k + Q.z l)))
      (-coeff (Z^2) (Q.z j) (Q.z j) (Q.z k) (Q.z l))
      (Z^2 * σ (Q.mask k l j * (Q.z k + Q.z l)))
      ((Z * σ (Q.mask k l i)) * -(Z * σ (Q.mask k l j))) := by
  refine ⟨D.left _ _,D.right _ _,D.left _ _,D.right _ _,?_,?_,?_,?_⟩
  · have he := D.filtered h i j
    rw [ite_eq_right h.1,smul_zero,sub_zero] at he
    rw [smul_mul_assoc,mul_smul_comm]
    linear_combination (norm := module) he
  · have he := D.filtered h j i
    rw [ite_eq_right h.1.symm,smul_zero,sub_zero,
      show coeff (Z^2) (Q.z j) (Q.z i) (Q.z k) (Q.z l) =
        coeff (Z^2) (Q.z i) (Q.z j) (Q.z k) (Q.z l) by
        unfold coeff;rw [mul_comm (Q.z j)⁻¹,mul_comm (Q.z j)]] at he
    rw [mul_smul_comm,smul_mul_assoc]
    linear_combination (norm := module) he
  · have he := D.filtered h i i
    rw [ite_eq_left rfl] at he
    rw [smul_mul_assoc,mul_smul_comm,map_mul _ (Q.mask k l i)]
    linear_combination (norm := module) -(Z * σ (Q.mask k l i)) • he
  have he := D.filtered h j j
  rw [ite_eq_left rfl] at he
  rw [smul_mul_assoc,mul_smul_comm,map_mul _ (Q.mask k l j)]
  linear_combination (norm := module) -(Z * σ (Q.mask k l j)) • he

theorem pair_left (h : Four i j k l) :
    slope (Z^2) (Q.z i) (Q.z j) (Q.z k) (Q.z l) • ((Z • D.B i i) * D.B i j) =
    offset (Z^2) (Q.z i) (Q.z j) (Q.z k) (Q.z l) • D.B i j := by
  have he := (D.pair h).via_left
  rw [smul_mul_assoc] at he
  rw [slope,offset,smul_mul_assoc]
  simp only [Phases.mask,mask] at he ⊢
  linear_combination (norm := module) he

theorem pair_right (h : Four i j k l) :
    slope (Z^2) (Q.z i) (Q.z j) (Q.z k) (Q.z l) • (D.B j i * (Z • D.B i i)) =
    offset (Z^2) (Q.z i) (Q.z j) (Q.z k) (Q.z l) • D.B j i := by
  have he := (D.pair h).via_right
  rw [mul_smul_comm] at he
  rw [slope,offset,mul_smul_comm]
  simp only [Phases.mask,mask] at he ⊢
  linear_combination (norm := module) he

end Blocks

end Quench.Potts.FourPhase.Central
