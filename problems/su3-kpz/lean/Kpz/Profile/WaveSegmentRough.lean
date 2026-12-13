import Kpz.Profile.WaveSegmentObservable
import Kpz.Profile.WaveSquareShort

/-!
# Moment bounds used to control the contour remainder
-/

noncomputable section

open MeasureTheory Filter Matrix Real
open scoped ENNReal Topology Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical

open Square Square.Disk Square.Disk.Table Square.Resampling

namespace Replacement

variable {n : ℕ} {e : Bool} {A B : Table n} {w z : ℂ}


variable {C H I X Y Z : Edge n} {A₀ : Table n} {p : Span n} {M r L : ℝ}

def Annulus (L : ℝ) (z : ℂ) := z ≠ 0 ∧ ‖z‖ ≤ 400*L ∧ ‖z⁻¹‖ ≤ 400*L

structure Small (e : Bool) (p : Span n) (C X : Edge n) (A : Table n)
    (r L M : ℝ) : Prop extends Fits e p C A where
  wide : 1 ≤ L
  large : 1000000 * L^2 ≤ M
  dimension : (n:ℝ)^2 ≤ M
  coeff : 0 ≤ r
  upper : r ≤ 1
  linear : ‖jet X‖ ≤ M
  error : ∀ z, ‖z‖ ≤ 400*L →
    ‖rail e C z - 1 - ((r:ℂ)*(1+z)) • jet X‖ ≤ r^2*M
  inverse : ∀ z, ‖z‖ ≤ 400*L → ‖(rail e C z)⁻¹‖ ≤ M
  square : ∀ z, Annulus L z → extreme (wave e A z) ≤ M
  part : ∀ z, Annulus L z → extreme (remainder e p C A z) ≤ M

lemma Small.enough (h : Small e p C X A r L M) : 4 ≤ M := by
  nlinarith [h.large,h.wide]

lemma Small.big (h : Small e p C X A r L M) : 1 ≤ M := by linarith [h.enough]

lemma Small.pos (h : Small e p C X A r L M) : 0 ≤ M := by linarith [h.big]

lemma Small.radial (h : Small e p C X A r L M) (hz : ‖z‖ ≤ 400*L) :
    ‖1+z‖ ≤ M := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_one]
  nlinarith [h.large,h.wide]

lemma norm_pair {U V : Operator n} {s t : ℝ} (hu : ‖U‖ ≤ s) (hv : ‖V‖ ≤ t) :
    ‖U*V‖ ≤ s*t :=
  (norm_mul_le _ _).trans (mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu))

lemma pad {a b : ℕ} {s : ℝ} (hs : 0 ≤ s) (hm : 1 ≤ M) (ha : a ≤ b) :
    s*M^a ≤ s*M^b := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm ha) hs

lemma combine {a b d : ℕ} {s : ℝ} (hs : 0 ≤ s) (hm : 4 ≤ M)
    (ha : a < d) (hb : b < d) : s*M^a + s*M^b ≤ s*M^d := by
  have hp : 1 ≤ M := by linarith
  have hd : d = d-1+1 := by omega
  apply (add_le_add (pad hs hp (show a ≤ d-1 by omega))
    (pad hs hp (show b ≤ d-1 by omega))).trans
  rw [← two_mul,show M^d = M^(d-1)*M by rw [← pow_succ,← hd]]
  nlinarith only [mul_nonneg (show 0 ≤ M-2 by linarith)
    (mul_nonneg hs (pow_nonneg (zero_le_one.trans hp) (d-1)))]

lemma Small.steering (h : Small e p C X A r L M) (hz : ‖z‖ ≤ 400*L) :
    ‖((r:ℂ)*(1+z)) • jet X‖ ≤ r*M^2 := by
  rw [norm_smul,norm_mul,Complex.norm_real,Real.norm_of_nonneg h.coeff,sq,← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (h.radial hz) h.coeff) h.linear
    (norm_nonneg _) (mul_nonneg h.coeff h.pos)

lemma Small.increment (h : Small e p C X A r L M) (hz : ‖z‖ ≤ 400*L) :
    ‖rail e C z - 1‖ ≤ r*M^3 := by
  let U := ((r:ℂ)*(1+z)) • jet X
  apply (norm_le_norm_sub_add (rail e C z-1) U).trans
  refine (add_le_add (h.error z hz) (h.steering hz)).trans ?_
  have he : r^2*M ≤ r*M^1 := by
    rw [pow_one]
    exact mul_le_mul_of_nonneg_right (by nlinarith [h.coeff,h.upper]) h.pos
  exact (add_le_add he le_rfl).trans (combine h.coeff h.enough (by decide) (by decide))

lemma Small.diff (h : Small e p C X A r L M) (g : Small e p H Y B r L M)
    (hz : ‖z‖ ≤ 400*L) : ‖rail e C z - rail e H z‖ ≤ r*M^4 := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ 1 _).trans
  rw [norm_sub_rev 1]
  exact (add_le_add (h.increment hz) (g.increment hz)).trans
    (combine h.coeff h.enough (by decide) (by decide))

lemma jump_eq (h : Fits e p C A) (H : Edge n) (z : ℂ) :
    jump e C H z = (rail e C z)⁻¹ * (rail e C z - rail e H z) := by
  rw [jump,mul_sub,Matrix.nonsing_inv_mul _ (rail_unit h.middle _ _)]

lemma Small.jump (h : Small e p C X A r L M) (g : Small e p H Y B r L M)
    (hz : ‖z‖ ≤ 400*L) : ‖Replacement.jump e C H z‖ ≤ r*M^5 := by
  rw [jump_eq h.toFits]
  exact (norm_pair (h.inverse z hz) (h.diff g hz)).trans_eq (by ring)

end Replacement

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical
