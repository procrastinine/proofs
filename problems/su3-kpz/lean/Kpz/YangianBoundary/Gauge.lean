import Kpz.YangianBoundary.PressureLimit

/-!
# Removing a scalar phase of the extra register

Each scalar normalization changes the energy by a multiple of the
identity, linear in the flows. The finite-cell construction remains
valid with this extra term.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic

variable {N d : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) (μ u : ℝ)

def adjust (A : Cell Flows) (l : Flows →ₗ[ℝ] ℝ) (j : ℕ) : Cell Flows :=
  { A with
    H := fun x => A.H x - (j * l x : ℝ) • 1
    hermitian := by
      intro x
      rw [conjTranspose_sub,A.hermitian,conjTranspose_smul,star_trivial,conjTranspose_one]
    affine := by
      intro x y a b h
      rw [A.affine _ _ _ _ h, map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      module }

lemma adjust_value (A : Cell Flows) (l : Flows →ₗ[ℝ] ℝ) (j : ℕ) (x : Flows) :
    (adjust A l j).value x = A.value x + A.weight * (j * l x) := by
  have h : ∀ t : ℝ, Real.log (partition (A.H x - t • 1) 1).re =
      t + Real.log (partition (A.H x) 1).re := by
    intro t
    rw [← Complex.coe_smul,partition,scalar_weight,trace_smul,smul_eq_mul,← Complex.ofReal_exp,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    change Real.log (Real.exp t * (partition (A.H x) 1).re) = _
    rw [Real.log_mul (Real.exp_pos _).ne' (partition_pos _ 1 (A.hermitian x)).ne',Real.log_exp]
  simp only [Cell.value,adjust]
  erw [h (j*l x)]
  ring

def shiftCell (l : Flows →ₗ[ℝ] ℝ) (n j : ℕ) : Cell Flows :=
  adjust (mixed Q v μ u n j) l j

lemma shiftCell_value (l : Flows →ₗ[ℝ] ℝ) (n j : ℕ) (x : Flows) :
    (shiftCell Q v μ u l n j).value x =
      (mixed Q v μ u n j).value x + j * l x := by
  rw [shiftCell,adjust_value,show (mixed Q v μ u n j).weight = 1 by rfl,one_mul]

def shifted (l : Flows →ₗ[ℝ] ℝ) :
    Splitting (pressures (excess Q v μ 0) (fun x => excess Q v μ u x + l x)) := by
  refine splitting id (shiftCell Q v μ u l) _ _ (eventually_gt_atTop 0) ?_ ?_
  · intro x
    simp only [shiftCell_value,Nat.cast_zero,zero_mul,add_zero]
    exact base Q v μ u x
  · intro x m ε hε
    filter_upwards [mixed_cost Q v μ u x m ε hε] with n hn j hj
    simp only [shiftCell_value,Nat.cast_add,Nat.cast_one]
    refine le_trans ?_ (hn j hj)
    exact le_of_eq (congrArg abs (by ring))

def scalarGauge : Flows →ₗ[ℝ] ℝ where
  toFun x := -(Q.S.pair.x Q.root / u^2) * x 0
  map_add' x y := by simp [mul_add]
  map_smul' t x := by simp [mul_left_comm]

def physical (m : ℕ) (x : Flows) :=
  pressures (excess Q v μ 0) (fun x => excess Q v μ u x + scalarGauge Q u x) m x

def corrected : Splitting (physical Q v μ u) := shifted Q v μ u (scalarGauge Q u)

lemma physical_difference (x : Flows) :
    physical Q v μ u 1 x - physical Q v μ u 0 x =
      excess Q v μ u x - Q.S.pair.x Q.root / u^2 * x 0 := by
  simp [physical,pressures,scalarGauge,sub_eq_add_neg]

end Kpz.Yangian.BoundaryRow
