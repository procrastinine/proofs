module

public import Quench.Potts.StripPaths
public import Quench.Matrices.PottsHeat
public import Quench.FK.Split

/-!
# Finite imaginary-time meshes of a Potts chain

A mesh consists of separate strips. Each step has one vertical bond
and one further bond per site. The latter can be horizontal or diagonal,
and the step size may change from one row to the next. The colour
labels on both faces of a strip remain free until a matrix is placed
between neighbouring strips.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

open Potts Matrix

/-- The second bond joins the next site either on the same row as the
upper endpoint of the vertical bond, or on the preceding row. -/
inductive Axis
| horizontal
| diagonal
deriving DecidableEq

variable {k n : ℕ} {J C : Type*}

abbrev Vertex (k n : ℕ) (J : Type*) := Fin k × Fin (n+2) × J

abbrev Edge (k n : ℕ) (J : Type*) := Fin k × Fin (n+1) × J × Bool

def rows (k n : ℕ) (J C : Type*) :
    (Vertex k n J → C) ≃ (Fin k → Fin (n+2) → J → C) where
  toFun c i l j := c (i,l,j)
  invFun x v := x v.1 v.2.1 v.2.2
  left_inv _ := rfl
  right_inv _ := rfl

structure Mesh (k n : ℕ) (J : Type*) where
  shift : Equiv.Perm J
  axis : Fin k → Fin (n+1) → Axis
  step : Fin k → Fin (n+1) → ℝ
  pos : ∀ i l, 0 < step i l

namespace Mesh

variable (M : Mesh k n J)

def lowerEnd (i : Fin k) (l : Fin (n+1)) : Fin (n+2) :=
  match M.axis i l with
  | .horizontal => l.succ
  | .diagonal => l.castSucc

def ends : Edge k n J → Vertex k n J × Vertex k n J
  | (i,l,j,true) => ((i,l.succ,j), (i,l.castSucc,j))
  | (i,l,j,false) => ((i,l.succ,M.shift j), (i,M.lowerEnd i l,j))

variable (C : Type*) [Fintype C] [Nonempty C]

def odds : Edge k n J → ℝ
  | (i,l,_,true) => (M.step i l)⁻¹
  | (i,l,_,false) => q C * M.step i l

def model : Model (Vertex k n J) (Edge k n J) where
  q := q C
  one_le := by unfold q; exact_mod_cast Fintype.card_pos
  ends := M.ends
  odds := M.odds C
  nonneg := by
    rintro ⟨i,l,j,b⟩
    cases b
    · exact mul_nonneg (Nat.cast_nonneg _) (M.pos i l).le
    · exact inv_nonneg.mpr (M.pos i l).le

variable [Fintype J] [DecidableEq C]

def layer (i : Fin k) (l : Fin (n+1)) : Matrix (J → C) (J → C) ℝ :=
  match M.axis i l with
  | .horizontal => rectangle M.shift (M.step i l)
  | .diagonal => T M.shift (M.step i l)

def transfer [DecidableEq J] (i : Fin k) : Matrix (J → C) (J → C) ℝ :=
  ringProduct (M.layer C i)

/-- The factors absorbed into the rows, one step size per vertical bond. -/
def scale : ℝ := ∏ i, ∏ l, ∏ _ : J, M.step i l

theorem scale_pos : 0 < M.scale :=
  prod_pos fun i _ => prod_pos fun l _ => prod_pos fun _ _ => M.pos i l

variable {C}

omit [Nonempty C] in
theorem layer_weight (c : Vertex k n J → C) (i : Fin k) (l : Fin (n+1)) :
    M.layer C i l (rows k n J C c i l.castSucc) (rows k n J C c i l.succ) =
    ∏ j, M.step i l * ∏ b, (1 + M.odds C (i,l,j,b) *
      δ (c (M.ends (i,l,j,b)).1) (c (M.ends (i,l,j,b)).2)) := by
  have hv (j : J) : M.step i l * (1 + (M.step i l)⁻¹ *
      δ (c (i,l.succ,j)) (c (i,l.castSucc,j))) =
      δ (c (i,l.succ,j)) (c (i,l.castSucc,j)) + M.step i l := by
    rw [mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ (M.pos i l).ne', one_mul, add_comm]
  simp only [Fintype.prod_bool, odds, ends, ← mul_assoc (M.step i l), hv, layer, lowerEnd]
  cases M.axis i l <;> rfl

theorem weights (c : Vertex k n J → C) :
    (∏ i, Strip.weight (M.layer C i) (rows k n J C c i)) =
      M.scale * (M.model C).spinWeight univ c := by
  simp only [Strip.weight, M.layer_weight, scale, Model.spinWeight, Fintype.prod_prod_type,
    prod_mul_distrib]
  rfl

end Mesh

end Quench.FK
