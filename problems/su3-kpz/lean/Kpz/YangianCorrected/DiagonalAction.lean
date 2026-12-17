import Kpz.YangianCorrected.SlotSymmetry

/-!
# Symmetries that survive compression
-/

noncomputable section
namespace Kpz.Yangian.Corrected.Symmetric

open PowerSeries Fundamental Kpz.Lax

variable {s : ℕ} {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
variable {q j : Triple A} {M : ℕ → Block A}

open Conjugation Finset
namespace Slots

variable {D : Type*} [Ring D] [Algebra ℂ D]
    {κ : B →ₗ[ℂ] D} {E : B} {R : Slots A B s}

lemma Projects.right_action (h : R.Projects E) (hk : Corner κ E)
    (X : Block A) (Y : A) (Z : B) :
    κ (Z * R.diagonal X Y) = κ Z * κ (R.diagonal X Y) := by
  calc
    _ = κ (Z * (R.diagonal X Y * E)) := by rw [← mul_assoc,hk.right]
    _ = κ (Z * (E * (R.diagonal X Y * E))) := by rw [h.stable]
    _ = _ := by rw [← mul_assoc,← mul_assoc,hk.right,hk.middle]

variable [StarRing A] [StarRing B]

lemma Compatible.adjoint (hr : R.Compatible) (X : Block A) (Y : A) :
    star (R.diagonal X Y) = R.diagonal (star X) (star Y) := by
  simp only [diagonal,star_add,star_sum,hr.physical]
  congr 1
  exact sum_congr rfl fun i _ => (slot_star (hu:=R.commute i) hr.physical (hr.auxiliary i) X).symm

lemma Projects.commutes (h : R.Projects E) (he : star E = E) (hr : R.Compatible)
    (X : Block A) (Y : A) : Commute E (R.diagonal X Y) := by
  have hz := congrArg star (h.stable (star X) (star Y))
  rw [star_mul,star_mul,he,hr.adjoint,star_star,star_star,mul_assoc,h.stable] at hz
  exact hz.symm

lemma Projects.left_action (h : R.Projects E) (he : star E = E) (hr : R.Compatible)
    (hk : Corner κ E) (X : Block A) (Y : A) (Z : B) :
    κ (R.diagonal X Y * Z) = κ (R.diagonal X Y) * κ Z := by
  rw [← hk.middle,← (h.commutes he hr X Y).eq,mul_assoc,hk.left]

lemma Projects.observed (h : R.Projects E) (he : star E = E) (hr : R.Compatible)
    (hk : Corner κ E) {X : Block A} {Y : A} {Z : B}
    (hz : Commute (R.diagonal X Y) Z) :
    Commute (κ (R.diagonal X Y)) (κ Z) := by
  change _ * _ = _ * _
  rw [← h.left_action he hr hk,← h.right_action hk,hz.eq]

end Slots
end Kpz.Yangian.Corrected.Symmetric
