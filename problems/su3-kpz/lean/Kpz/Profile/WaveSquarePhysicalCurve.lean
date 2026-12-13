import Kpz.Profile.WaveSquareEmpty
import Kpz.Profile.WaveSquareMirror
import Kpz.Profile.WaveSquareReversal
import Kpz.Profile.WaveSquareProcess

/-!
# Symmetries of the finite-colour path on the Fourier circle

The kernel for zero length is constant, so the initial correction to the
sign operator vanishes. At any later length reflection and exchange
supply the two symmetries used in the comparison with the Schur flow.
-/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical

open Square Square.Circle Schur

variable (n : ℕ) [NeZero n] {t : ℝ}

def regular (t : ℝ) : Kernels :=
  if ht : 0 ≤ t then Square.Circle.correction (analytic n ht) else 0

lemma regular_of_nonneg (ht : 0 ≤ t) : regular n t = Square.Circle.correction (analytic n ht) := by
  rw [regular,dite_eq_left ht]

lemma quotient (ht : 0 ≤ t) (x y : Point) :
    (mode 1 y - mode 1 x) * regular n t (x,y) =
      2 * mode 1 y * (kernel n t (mode 1 x,mode 1 y) - 1) := by
  rw [regular_of_nonneg n ht,correction_formula _ (fun a _ => diagonal n ht a)]

lemma regular_start : regular n 0 = 0 := by
  apply Kernels.unique
  intro x y
  rw [quotient n le_rfl,initial_kernel]
  simp

lemma regular_self (ht : 0 ≤ t) {B : Op Space}
    (hk : ∀ i : ℤ, B (basis i) = if 0 ≤ i then basis i else -(basis i)) :
    IsSelfAdjoint (deterministic B (regular n) t) := by
  rw [IsSelfAdjoint,deterministic,star_add,sign_self hk]
  congr 1
  apply self_kernel (quotient n ht)
  intro x y
  rw [conjugate n ht,inv_mode,inv_mode,← reciprocal n ht (active _ _) (active _ _)]

lemma regular_reversal (ht : 0 ≤ t) {B J : Op Space}
    (hk : ∀ i : ℤ, B (basis i) = if 0 ≤ i then basis i else -(basis i))
    (hj : ∀ i : ℤ, J (basis i) = basis (-i-1)) :
    deterministic B (regular n) t * J = -(J * deterministic B (regular n) t) := by
  rw [deterministic,add_mul,mul_add,neg_add,reverse_sign hj hk]
  congr 1
  exact mirror_kernel (quotient n ht)
    (fun _ _ => (reciprocal n ht (active _ _) (active _ _)).symm) hj

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical
