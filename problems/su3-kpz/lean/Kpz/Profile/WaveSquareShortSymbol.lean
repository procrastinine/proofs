module

public import Kpz.Profile.WaveSquareShiftDirections
public import Kpz.Profile.WaveSquareImpulseMean

/-!
# The short-edge operator through second order

The two orientations use opposite signs of the spectral coordinate.
Passing to the inverse multiplier reverses the linear term once more.
Entrywise Cauchy bounds give an operator estimate before averaging.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix.Norms.Operator ComplexConjugate NNReal

namespace Kpz.Profile.UniformColour.Certificate.Square

namespace Cauchy

variable {n : ℕ} {R : Type*} [NormedAddCommGroup R]

lemma colours_norm {M : ℝ} (A : Colours n R) (h : ∀ i j, ‖A i j‖ ≤ M) :
    ‖A‖ ≤ (n:ℝ)^2*M := by
  have hh : ‖A‖ ≤ ∑ i, ∑ j, ‖A i j‖ := by
    rw [Matrix.linfty_opNorm_def]
    simp only [← coe_nnNorm,← NNReal.coe_sum,NNReal.coe_le_coe]
    refine Finset.sup_le fun i hi => ?_
    exact Finset.single_le_sum (f := fun i => ∑ j, ‖A i j‖₊) (fun _ _ => bot_le) hi
  refine hh.trans ((Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => h i j))).trans ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [sq,mul_assoc]

end Cauchy

namespace Circle

open Disk Schur Square.Cauchy Symbol

variable {n : ℕ} {X : Disk.Table.Edge n} {r : ℝ}

lemma view_continuous (b : Bool) (X : Disk.Table.Edge n) : Continuous (Disk.Table.view b X) := by
  have h : Continuous (Disk.Table.value X) :=
    Disk.Table.value_continuous.comp (continuous_const.prodMk continuous_id)
  cases b
  · exact h
  exact (h.comp Complex.continuous_conj).matrix_conjTranspose

def short (e b : Bool) (r : ℝ) (X : Disk.Table.Edge n) : Symbol.Table n :=
  Matrix.of fun i j => ⟨fun x => Disk.Table.view b X (r*coordinate e x) i j,
    ((view_continuous b X).comp (continuous_const.mul (continuous_coordinate e))).matrix_elem i j⟩

def slopeSymbol (e b : Bool) (X : Disk.Table.Edge n) : Symbol.Table n :=
  if b = e then linearEdge (direction e) X else -linearEdge (direction e) X

def residualSymbol (e b : Bool) (r : ℝ) (X : Disk.Table.Edge n) :=
  short e b r X - 1 - r • slopeSymbol e b X - r^2 • secondEdge b (direction e) X

lemma residual_entry (e b : Bool) (r : ℝ) (X : Disk.Table.Edge n) (i j : Fin n) (x : Point) :
    residualSymbol e b r X i j x =
      Disk.Table.view b X (r*coordinate e x) i j - (1:MatrixAt n) i j -
      r*coordinate e x * (if b then Disk.Table.jet X i j else -(Disk.Table.jet X i j)) -
      ((r:ℂ)*coordinate e x)^2 * Disk.Table.bend b X i j := by
  have ho : (1:Symbol.Table n) i j x = (1:MatrixAt n) i j :=
    congrArg (fun A : MatrixAt n => A i j) (map_one (Symbol.value x))
  simp only [residualSymbol,short,Matrix.sub_apply,Matrix.smul_apply,Matrix.of_apply,
    ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.coe_mk,ho,secondEdge,paint,
    ContinuousMap.mul_apply,Complex.real_smul,smul_eq_mul]
  rw [affine_coordinate]
  cases e <;> cases b <;>
    simp [slopeSymbol,linearEdge,paint] <;> ring

lemma residual_bound (h : Disk.Table.Ready X) (e b : Bool) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    ‖applyMatrix (residualSymbol e b r X)‖ ≤ r^3 * (8*(n:ℝ)^2*Disk.Table.size 0 X) := by
  have hm := Disk.Table.size_pos 0 X
  rw [show r^3 * (8*(n:ℝ)^2*Disk.Table.size 0 X) =
    (n:ℝ)^2 * (Disk.Table.size 0 X * (r*2)^3) by ring]
  apply colours_norm
  intro i j
  refine (multiplier_norm _).trans ((ContinuousMap.norm_le_of_nonempty _).mpr ?_)
  intro x
  have hh : ‖(r:ℂ) * coordinate e x‖ ≤ r*2 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left (coordinate_norm e x) hr
  rw [residual_entry]
  exact (h.expansion b i j (hh.trans (by linarith))).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh _) hm)

lemma paint_mul (f : Symbol) (A : MatrixAt n) :
    applyMatrix (paint f A) = paint (multiplier f) A := by
  ext i j : 1
  rw [applyMatrix_apply,paint,paint,Matrix.of_apply,Matrix.of_apply,map_smul]

lemma applyMatrix_scale (r : ℝ) (F : Symbol.Table n) : applyMatrix (r • F) = r • applyMatrix F := by
  ext i j : 1
  exact multiplier.map_smul_of_tower r (F i j)

lemma residual_operator (e b : Bool) (r : ℝ) (X : Disk.Table.Edge n) :
    applyMatrix (residualSymbol e b r X) =
      applyMatrix (short e b r X) - 1 -
      r • (if b = e then linearEdge (multiplierAt e) X else -linearEdge (multiplierAt e) X) -
      r^2 • secondEdge b (multiplierAt e) X := by
  rw [residualSymbol,map_sub,map_sub,map_sub,map_one]
  rw [applyMatrix_scale,applyMatrix_scale]
  unfold slopeSymbol linearEdge secondEdge multiplierAt
  by_cases he : b = e <;> simp only [he,ite_true,ite_false,map_neg,paint_mul,map_mul]

end Circle

end Kpz.Profile.UniformColour.Certificate.Square
