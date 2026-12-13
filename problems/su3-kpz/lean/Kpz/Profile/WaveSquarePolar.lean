module

public import Kpz.Profile.WaveSquareLift
public import Kpz.Profile.WaveSquareEndpoint
public import Mathlib.Analysis.Matrix.Order

/-!
# Distances for an oblique block

For a full column matrix X, the square root of its inverse Gram matrix
normalizes its columns. All retained distances depend only on the Gram
matrix, so a choice of coordinates on the image of X is unnecessary.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Kpz.Profile.UniformColour.Certificate.Square.Rotation

open Angular

variable {d k : ℕ}

def polarBlock (X : Matrix (Fin d) (Fin k) ℂ) : SquareMatrix k :=
  CFC.sqrt ((Xᴴ * X)⁻¹)

theorem polar_gram (X : Matrix (Fin d) (Fin k) ℂ) :
    (polarBlock X)ᴴ * polarBlock X = (Xᴴ * X)⁻¹ := by
  rw [polarBlock,(CFC.sqrt_nonneg _).posSemidef.isHermitian.eq]
  exact CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self X).inv.nonneg

theorem polar_projection {X E : Matrix (Fin d) (Fin k) ℂ} (h : Eᴴ * X = 1) :
    Angular.Projection X (polarBlock X) := by
  have hx : (Xᴴ*X).PosDef := PosDef.conjTranspose_mul_self _ fun u v he => by
    simpa only [mulVec_mulVec,h,one_mulVec] using congrArg (Eᴴ.mulVec) he
  have hi : IsUnit (Xᴴ*X).det := isUnit_iff_ne_zero.mpr
    ((posSemidef_conjTranspose_mul_self X).posDef_iff_det_ne_zero.mp hx)
  have hb : (polarBlock X)ᴴ = polarBlock X :=
    (CFC.sqrt_nonneg _).posSemidef.isHermitian.eq
  rw [Angular.Projection,conjTranspose_mul,hb,Matrix.mul_assoc,
    ← Matrix.mul_assoc Xᴴ X,← Matrix.mul_assoc]
  apply mul_eq_one_comm.mp
  rw [← Matrix.mul_assoc,← hb,show (polarBlock X)ᴴ * (polarBlock X)ᴴ = (Xᴴ*X)⁻¹ by
    rw [hb,← polar_gram,hb],nonsing_inv_mul _ hi]

def distanceScore (j : ℕ) (i : Fin (k-j)) (A : SquareMatrix k) :=
  (((Angular.frame (Nat.sub_le k j))ᴴ * A * Angular.frame (Nat.sub_le k j))⁻¹ i i).re⁻¹

lemma distanceScore_gram (B : SquareMatrix k) (j : ℕ) (i : Fin (k-j)) :
    distanceScore j i (Bᴴ * B) = (Angular.inverseEntry B j i)⁻¹ := by
  simp only [distanceScore,Angular.inverseEntry,Angular.retained,conjTranspose_mul,Matrix.mul_assoc]

lemma distanceScore_polar (X : Matrix (Fin d) (Fin k) ℂ) (j : ℕ) (i : Fin (k-j)) :
    distanceScore j i ((Xᴴ * X)⁻¹) = (Angular.inverseEntry (polarBlock X) j i)⁻¹ := by
  rw [← polar_gram,distanceScore_gram]

lemma Coefficients.distanceScore {Ω : Type*} [MeasurableSpace Ω] {A : Ω → SquareMatrix k}
    (h : Coefficients A) (j : ℕ) (i : Fin (k-j)) :
    Measurable (fun z => Rotation.distanceScore j i (A z)) := by
  let Q := Angular.frame (Nat.sub_le k j)
  have ht := (((Coefficients.const Qᴴ).mul h).mul (Coefficients.const Q)).inv.entry i i
  exact (Complex.continuous_re.measurable.comp ht).inv

end Kpz.Profile.UniformColour.Certificate.Square.Rotation

