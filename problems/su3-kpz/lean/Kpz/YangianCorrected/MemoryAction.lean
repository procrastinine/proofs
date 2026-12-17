import Kpz.YangianCorrected.CellMemory
import Kpz.YangianCorrected.CellBound

/-!
# Alternating boundary conditions for the action on observables

Once the choices are expanded each word acts by a single conjugation.
Restoring the fixed initial conjugation has no cost in the operator norm.
-/

noncomputable section

namespace Kpz.Yangian.Corrected.CellWord

open Window
variable {A : Type*} [NormedRing A] [StarRing A] {d l k n : ℕ}


def component (W : Steps A) (d l k : ℕ) (c : List ℕ) (X : A) :=
  (rotate _ (row W l k)⁻¹ * linked (rotate _) (cells W d k c)) X

lemma component_expand (U : Steps A) (hl : l+d ≤ k) {c : List ℕ}
    (ht : ∀ j ∈ c, d ≤ j) (X : A) :
    component (truncate U d) d l k c X =
      ∑ i, coefficient c.length i •
        let V := product (masked U (memory d k c i) l) l (k+c.sum)
        ((V⁻¹ : unitary A) : A) * X * (V : A) := by
  let E : AddMonoid.End A →+ A :=
    {toFun f := f X, map_zero' := rfl, map_add' := fun _ _ => rfl}
  unfold component
  change E (rotate A (row (truncate U d) l k)⁻¹ * linked (rotate A) (cells (truncate U d) d k c)) = _
  rw [linked_memory (rotate A) U hl ht,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  congr 1
  let V := product (masked U (memory d k c i) l) l (k+c.sum)
  change ((V⁻¹ : unitary A) : A) * X * ((V⁻¹⁻¹ : unitary A) : A) = _
  rw [inv_inv]

lemma component_norm [CStarRing A] (W : Steps A) (d l k : ℕ) (c : List ℕ) (X : A) :
    ‖component W d l k c X‖ = ‖linked (rotate _) (cells W d k c) X‖ := by
  let V := row W l k
  let Y := linked (rotate _) (cells W d k c) X
  change ‖((V⁻¹ : unitary A) : A) * Y * ((V⁻¹⁻¹ : unitary A) : A)‖ = _
  rw [CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]

end Kpz.Yangian.Corrected.CellWord

