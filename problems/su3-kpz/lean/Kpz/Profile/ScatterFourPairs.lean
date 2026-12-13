import Kpz.Profile.ScatterFourRegisters
import Kpz.Profile.ScatterFourScalar
import Kpz.Profile.ScatterFusionSimilarity

/-!
# Exchanges of neighboring registers in two rectangular pairs

The normalized exchange fixes the fourfold highest vector. It acts
on the two neighboring generators as in the two-register problem
and commutes with the two remaining generators.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound

namespace Kpz.Profile.Scatter.RectangleModule

open Braid

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {d a s : ℕ} [NeZero d] (R : RectangleModule ι d a s) (ha₀ : 1 ≤ a) (ha : a < d)

def fourTop := pairVector R.pairTop R.pairTop

def spin₁ := (front ι).mapMatrix R.pairA
def spin₂ := (front ι).mapMatrix R.pairB
def spin₃ := (back ι).mapMatrix R.pairA
def spin₄ := (back ι).mapMatrix R.pairB

def move₁ (t : ℂ) := front ι (R.stripMatrix ha₀ ha t)
def move₂ (t : ℂ) := middle ι (R.stripMatrix ha₀ ha t)
def move₃ (t : ℂ) := back ι (R.stripMatrix ha₀ ha t)

lemma spin₁_eq : R.spin₁ = (outside ι).mapMatrix R.pairA := by
  ext i j : 1
  exact (first_slot (R.centered i j)).symm

lemma spin₂_eq : R.spin₂ = (middle ι).mapMatrix R.pairA := by
  ext i j : 1
  exact (second_slot (R.centered i j)).symm

lemma spin₃_eq : R.spin₃ = (middle ι).mapMatrix R.pairB := by
  ext i j : 1
  exact (third_slot (R.centered i j)).symm

lemma spin₄_eq : R.spin₄ = (outside ι).mapMatrix R.pairB := by
  ext i j : 1
  exact (fourth_slot (R.centered i j)).symm

lemma strip_zero : R.stripMatrix ha₀ ha 0 = 1 := by
  rw [R.stripMatrix_eq ha₀ ha (by simp), R.exchange_zero]

lemma adjacent₁ : Adjacent R.spin₁ R.spin₂ R.spin₃ R.spin₄ R.fourTop (R.move₁ ha₀ ha) := by
  constructor
  · intro t ht
    apply (R.strip_spec ha₀ ha ht).extend (front ι)
    rw [fourTop, front, pairVector_aux, (R.strip_spec ha₀ ha ht).highest]
  · exact fun t i j => aux_site_comm _ (R.pairA i j)
  · exact fun t i j => aux_site_comm _ (R.pairB i j)
  · rw [move₁, strip_zero, map_one]
  intro t ht
  rw [move₁, move₁, ← map_mul, R.strip_inverse ha₀ ha ht, map_one]

lemma adjacent₂ : Adjacent R.spin₂ R.spin₃ R.spin₁ R.spin₄ R.fourTop (R.move₂ ha₀ ha) := by
  rw [spin₁_eq, spin₂_eq, spin₃_eq, spin₄_eq]
  constructor
  · intro t ht
    exact (R.strip_spec ha₀ ha ht).extend (middle ι)
      (middle_fixed (R.strip_spec ha₀ ha ht).highest)
  · exact fun t i j => (middle_outside _ (R.pairA i j)).eq
  · exact fun t i j => (middle_outside _ (R.pairB i j)).eq
  · rw [move₂, strip_zero, map_one]
  intro t ht
  rw [move₂, move₂, ← map_mul, R.strip_inverse ha₀ ha ht, map_one]

lemma adjacent₃ : Adjacent R.spin₃ R.spin₄ R.spin₂ R.spin₁ R.fourTop (R.move₃ ha₀ ha) := by
  constructor
  · intro t ht
    apply (R.strip_spec ha₀ ha ht).extend (back ι)
    rw [fourTop, back, pairVector_site, (R.strip_spec ha₀ ha ht).highest]
  · exact fun t i j => (aux_site_comm (R.pairB i j) _).symm
  · exact fun t i j => (aux_site_comm (R.pairA i j) _).symm
  · rw [move₃, strip_zero, map_one]
  intro t ht
  rw [move₃, move₃, ← map_mul, R.strip_inverse ha₀ ha ht, map_one]

lemma far_commute (x y : ℂ) : Commute (R.move₁ ha₀ ha x) (R.move₃ ha₀ ha y) :=
  aux_site_comm _ _

lemma four_scalar : Braid.Scalar R.spin₁ R.spin₂ R.spin₃ R.spin₄ R.fourTop :=
  R.pair_joint.scalar

include ha in
lemma spin₁_quadratic : TwoPoint R.spin₁ (halfWidth a s) :=
  extend_quadratic (R.pairA_quadratic ha.le) _ conjTranspose_auxHom

include ha in
lemma spin₂_quadratic : TwoPoint R.spin₂ (halfWidth a s) :=
  extend_quadratic (R.pairB_quadratic ha.le) _ conjTranspose_auxHom

include ha in
lemma spin₃_quadratic : TwoPoint R.spin₃ (halfWidth a s) :=
  extend_quadratic (R.pairA_quadratic ha.le) _ conjTranspose_siteHom

include ha in
lemma spin₄_quadratic : TwoPoint R.spin₄ (halfWidth a s) :=
  extend_quadratic (R.pairB_quadratic ha.le) _ conjTranspose_siteHom

end Kpz.Profile.Scatter.RectangleModule
