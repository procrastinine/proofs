module

public import Quench.Potts.Columns.FieldMesh
public import Quench.Kubo.SpatialField
public import Quench.Matrices.GramFieldWord

/-!
# Short time steps with arbitrary spatial fields
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Spatial.Arcs

open Heat Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] {n m p l k : ℕ} {a b c β : ℝ}
local notation "X" => (Fin n → C)

/-- A product of site functions that can serve as the detector. -/
def probe (u : Fin n → C → ℝ) : Matrix X X ℝ :=
  Matrix.diagonal fun x => ∏ i, u i (x i)

def source (g : Fin n → C → ℝ) (x : X) := ∑ j, g j (x j)

omit [Fintype C] in
theorem probe_one : probe (C := C) (n := n) (fun _ _ => 1) = 1 := by simp [probe]

omit [Fintype C] in
theorem source_matrix (g : Fin n → C → ℝ) :
    Kubo.spinField g = Matrix.diagonal (source g) := by
  ext x y
  by_cases h : x = y <;>
    simp [Kubo.spinField,Twist.site,source,Matrix.sum_apply,h]

omit [Fintype C] in
theorem source_zero : Kubo.spinField (C := C) (n := n) (fun _ _ => 0) = 0 := by
  simp [source_matrix]
  ext x
  simp [source]

def step (t s : ℝ) (g : Fin n → C → ℝ) (d : ℝ) :=
  Matrix.diagonal (fun x : X => Real.exp (d*s*source g x)) * rectangle (finRotate n) (d*t)

theorem step_zero (t s : ℝ) (g : Fin n → C → ℝ) : step t s g 0 = 1 := by
  simp [step,rectangle_zero]

theorem step_deriv (t s : ℝ) (g : Fin n → C → ℝ) (x y : X) :
    HasDerivAt (fun d => step t s g d x y)
      ((t • G (C := C) (finRotate n) + s • Kubo.spinField g) x y) 0 := by
  have h : HasDerivAt (fun d : ℝ => rectangle (finRotate n) (d*t) x y)
      (G (finRotate n) x y * t) 0 := by
    have ht := (hasDerivAt_id' (0:ℝ)).mul_const t
    simpa only [Function.comp_def,one_mul] using
      HasDerivAt.comp 0 (by rw [zero_mul];exact rectangle_deriv (finRotate n) x y :
        HasDerivAt (fun d => rectangle (finRotate n) d x y) _ ((0:ℝ)*t)) ht
  have hg := (((hasDerivAt_id' (0:ℝ)).mul_const s).mul_const (source g x)).exp
  simp only [step,Matrix.diagonal_mul,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  refine (hg.fun_mul h).congr_deriv ?_
  by_cases he : x = y <;> simp [source_matrix,rectangle_zero,he] <;> ring

/-- The time and the field integral are independent inputs to a segment. -/
def segment (t s : ℝ) (g : Fin n → C → ℝ) :=
  NormedSpace.exp (t • G (C := C) (finRotate n) + s • Kubo.spinField g)

theorem segment_limit [Nonempty C] (t s : ℝ) (g : Fin n → C → ℝ) :
    Tendsto (fun m : ℕ => step t s g (1/m)^m) atTop (𝓝 (segment t s g)) := by
  have h := Heat.matrix_limit (step_zero t s g) (step_deriv t s g) 1
  rw [one_smul] at h
  exact h

theorem segment_bare (t : ℝ) (g : Fin n → C → ℝ) :
    segment t 0 g = NormedSpace.exp (t • G (C := C) (finRotate n)) := by simp [segment]

theorem segment_zero (t s : ℝ) :
    segment t s (C := C) (n := n) (fun _ _ => 0) =
      NormedSpace.exp (t • G (C := C) (finRotate n)) := by simp [segment,source_zero]

/-- All scalar shifts of the Hamiltonian cancel in a normalized reading.
For the spatial comparison it is convenient to use the shift two. -/
theorem bare_eq (t : ℝ) :
    NormedSpace.exp (t • G (C := C) (finRotate n)) =
      heat (finRotate n) (n*2) t := by
  simp [heat,G,mul_comm]

end Quench.Potts.Spatial.Arcs
end
