import Kpz.Profile.WaveSegmentObservable

/-!
# A contour coefficient for a single variation of the input
-/

noncomputable section

open MeasureTheory Filter Matrix Real
open scoped ENNReal Topology Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical

open Square Square.Disk Square.Disk.Table Square.Resampling

namespace Replacement

variable {n : ℕ} {e : Bool} {A B : Table n} {w z : ℂ}


def lead (c : ℂ) (R : ℝ) (U : Operator n) (V : ℂ → Operator n) (X : Edge n) : ℂ :=
  circleAverage (fun z => (1+c)*Contour.kernel c z * normalized (U * V z * jet X * (V z)⁻¹)) 0 R

lemma lead_congr {R : ℝ} (hR : 0 < R) {V W : ℂ → Operator n} (h : ∀ z, z ≠ 0 → V z = W z)
    (c : ℂ) (U : Operator n) (X : Edge n) :
    lead c R U V X = lead c R U W X := by
  apply circleAverage_congr_sphere
  intro z hz
  rw [abs_of_pos hR] at hz
  dsimp only
  rw [h z (Contour.radius_ne hR hz)]

end Replacement

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical
