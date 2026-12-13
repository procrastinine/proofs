module

public import Quench.Three.Fusion.Local
public import Quench.FK.Grid

/-!
# Real local cancellations for a square with three colours

Four centred spin functions match the two possible orientations of
a nearest-neighbour bond. Moving a cyclic twist between its two
sides gives a vanishing sum for every choice of the endpoint colours.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Slit

open Real FK

def R := √3
def a := 2-R
def b := R-1

theorem R_sq : R^2 = 3 := Real.sq_sqrt (by norm_num)
theorem R_pos : 0 < R := Real.sqrt_pos.mpr (by norm_num)
theorem R_bounds : 3/2 < R ∧ R < 2 := by
  constructor <;> nlinarith [R_sq,R_pos]

theorem a_mem : a ∈ Set.Icc (0:ℝ) 1 := by
  unfold a
  constructor <;> linarith [R_bounds.1,R_bounds.2]

theorem b_mem : b ∈ Set.Icc (0:ℝ) 1 := by
  unfold b
  constructor <;> linarith [R_bounds.1,R_bounds.2]

def W (d : Colour) := 1 + R * δ d 0

theorem W_eq (x y : Colour) : W (y-x) = Grid.W x y := by
  simp [W,Grid.W,R,δ,q,Colour,sub_eq_zero,eq_comm]

def A : Colour → ℝ := ![1,-a,-b]
def B : Colour → ℝ := ![-1,b,a]
def C : Colour → ℝ := ![-b,-a,1]
def D : Colour → ℝ := ![a,b,-1]

theorem A_zero : ∑ c, A c = 0 := by simp [Colour, Fin.sum_univ_succ,A,a,b]; ring
theorem B_zero : ∑ c, B c = 0 := by simp [Colour, Fin.sum_univ_succ,B,a,b]; ring
theorem C_zero : ∑ c, C c = 0 := by simp [Colour, Fin.sum_univ_succ,C,a,b]; ring
theorem D_zero : ∑ c, D c = 0 := by simp [Colour, Fin.sum_univ_succ,D,a,b]; ring

@[simp] theorem A_at : A 0 = 1 := rfl
@[simp] theorem B_at : B 0 = -1 := rfl
@[simp] theorem C_at : C 0 = -b := rfl
@[simp] theorem D_at : D 0 = a := rfl
@[simp] theorem A_minus : A (-1) = -b := rfl
@[simp] theorem B_minus : B (-1) = a := rfl
@[simp] theorem C_minus : C (-1) = 1 := rfl
@[simp] theorem D_minus : D (-1) = -1 := rfl

theorem horizontal (x y : Colour) :
    W (y-x-1) * (A x + B (y-1)) + W (y-x) * (C x + D y) = 0 := by
  fin_cases x <;> fin_cases y <;>
    norm_num [A,B,C,D,W,δ,Colour,a,b,show (-2-1 : Fin 3) = 0 by decide] <;>
    first | ring1 | nlinarith [R_sq]

theorem vertical (x y : Colour) :
    W (y-x-1) * (B x + D y) + W (y-x) * (A x + C y) = 0 := by
  fin_cases x <;> fin_cases y
  case «1».«0» =>
    change W ((0:Colour)-1-1) * (b+a) + W ((0:Colour)-1) * (-a + -b) = 0
    rw [show W ((0:Colour)-1-1) = 1 by simp [W,δ,show (-1-1 : Colour) ≠ 0 by decide],
      show W ((0:Colour)-1) = 1 by simp [W,δ]]
    ring
  all_goals norm_num [A,B,C,D,W,δ,Colour,a,b,show (-2-1 : Fin 3) = 0 by decide]
  all_goals nlinarith [R_sq]

end Quench.Potts.Three.Slit
