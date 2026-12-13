module

public import Quench.Matrices.GramRatio
public import Quench.Matrices.GramExponential
public import Quench.Kubo.Evolution
public import Quench.Potts.Columns.Heat

/-!
# A static perturbation at a single site

Exponentiate the diagonal field at each mesh step. The derivative
of that step at zero is the sum of the row generator and the site
perturbation. The scalar energy shift is independent of the field.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Spatial.Field

open Heat Matrix
open scoped Classical
variable {C : Type*} [Fintype C] [DecidableEq C] {n m L j : ℕ}
    {β t s : ℝ}
local notation "X" => (Fin n → C)

def row (β s : ℝ) (i : Fin n) (f : C → ℝ) (d : ℝ) :=
  diagonal (fun a : X => Real.exp (d * s * f (a i))) *
    rectangle (finRotate n) (d*β)

theorem row_zero (β s : ℝ) (i : Fin n) (f : C → ℝ) : row β s i f 0 = 1 := by
  simp [row,rectangle_zero]

theorem row_deriv (β s : ℝ) (i : Fin n) (f : C → ℝ) (a b : X) :
    HasDerivAt (fun d => row β s i f d a b)
      ((β • G (C := C) (finRotate n) + s • Twist.site i f) a b) 0 := by
  have h : HasDerivAt (fun d : ℝ => rectangle (finRotate n) (d*β) a b)
      (G (finRotate n) a b * β) 0 := by
    have ht := (hasDerivAt_id' (0:ℝ)).mul_const β
    simpa only [Function.comp_def,one_mul] using
      HasDerivAt.comp 0 (by rw [zero_mul];exact rectangle_deriv (finRotate n) a b :
        HasDerivAt (fun d => rectangle (finRotate n) d a b) _ ((0:ℝ)*β)) ht
  have hg := (((hasDerivAt_id' (0:ℝ)).mul_const s).mul_const (f (a i))).exp
  simp only [row,Matrix.diagonal_mul,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  refine (hg.fun_mul h).congr_deriv ?_
  by_cases he : a = b <;> simp [Twist.site,rectangle_zero,he] <;> ring

variable [Nonempty C]

def Z (β s : ℝ) (i : Fin n) (f : C → ℝ) :=
  trace (NormedSpace.exp (β • ((n * bulkEnergy C) • (1 : Matrix X X ℝ) - H (finRotate n)) +
    s • Twist.site i f))

abbrev Z₀ (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C] (β : ℝ) (n : ℕ) :=
  trace (Kubo.heatMatrix C n β)

theorem Z_zero (β : ℝ) (i : Fin n) (f : C → ℝ) : Z β 0 i f = Z₀ C β n := by
  rw [Z,zero_smul,add_zero]
  rfl

def scalar (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C] (β : ℝ) :=
  Real.exp (β*(bulkEnergy C-2))

def approx (β s : ℝ) (i : Fin n) (f : C → ℝ) (m : ℕ) :=
  scalar C β ^ n * trace (row β s i f (1 / m) ^ m)

theorem approx_limit (β s : ℝ) (i : Fin n) (f : C → ℝ) :
    Tendsto (approx β s i f) atTop (𝓝 (Z β s i f)) := by
  have h := Heat.trace_limit (Heat.matrix_limit (row_zero β s i f) (row_deriv β s i f) 1)
  rw [one_smul] at h
  have he : β • ((n * bulkEnergy C) • (1 : Matrix X X ℝ) - H (finRotate n)) +
      s • Twist.site i f =
      ((n:ℝ)*(β*(bulkEnergy C-2))) • (1 : Matrix X X ℝ) +
        (β • G (C := C) (finRotate n) + s • Twist.site i f) := by
    rw [G,Fintype.card_fin,← add_assoc,show (n:ℝ)*(β*(bulkEnergy C-2)) =
      β * (n*bulkEnergy C-2*n) by ring, ← smul_smul β ((n:ℝ)*bulkEnergy C-2*n), ← smul_add, sub_smul,
      sub_add_sub_cancel]
  rw [Z,he,Heat.add_identity,trace_smul,smul_eq_mul,Real.exp_nat_mul]
  exact h.const_mul _

end Quench.Potts.Spatial.Field
end
