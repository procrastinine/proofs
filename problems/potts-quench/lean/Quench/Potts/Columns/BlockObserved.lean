module

public import Quench.Potts.Columns.BlockLimit

/-!
# Changing the circumference with a fixed quantum detector
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Spatial.Slab

open Matrix Heat
open scoped Classical

universe u
variable {C Y : Type u} [Fintype C] [DecidableEq C] [Fintype Y] [DecidableEq Y]
  {β d : ℝ} {n l p : ℕ} {a : C → ℝ}

local notation "Ω" n:arg => (Fin n → C)
local notation "Op" n:arg => (Matrix (Fin n → C) (Fin n → C) ℂ)


open Kubo NormedSpace Metric
open scoped Matrix.Norms.Operator

def front (l : ℕ) (D : Op n) := join D (1 : Op l)
def back (n : ℕ) (E : Op l) := join (1 : Op n) E

omit [Fintype C] in
theorem front_smul (l : ℕ) (z : ℂ) (D : Op n) :
    front l (z • D) = z • front l D := by
  ext x y
  simp [front,join,mul_assoc]

omit [Fintype C] in
theorem back_smul (n : ℕ) (z : ℂ) (E : Op l) :
    back n (z • E) = z • back n E := by
  ext x y
  simp [back,join,mul_left_comm]

omit [Fintype C] [DecidableEq C] in
theorem reflect_smul (z : ℂ) (D : Op n) : reflect (z • D) = star z • reflect D := by
  ext x y
  simp [reflect]

theorem display_smul (β : ℝ) (a : C → ℝ) (D : Op n) (l : ℕ) (z : ℂ) :
    display β a (z • D) l =
      traceMoment (X β a (n+l)) (front l D) z / ((Z β a (n+l) : ℝ) : ℂ) := by
  have he : join (1 : Op n) (0 : Op l) = 0 := by ext x y; simp [join]
  rw [display,insert,he,add_zero,traceMoment]
  rw [show join (z • D) (1 : Op l) = _ from front_smul l z D]

theorem insert_smul (β : ℝ) (a : C → ℝ) (D : Op n) (z : ℂ) :
    insert β a (z • D) (reflect (z • D)) =
      trace (exp (X β a (n+n) + z • front n D + star z • back n (reflect D))) := by
  rw [insert,reflect_smul]
  rw [show join (z • D) (1 : Op n) = _ from front_smul n z D,
    show join (1 : Op n) (star z • reflect D) = _ from back_smul n (star z) (reflect D)]

def expected (β : ℝ) (a : C → ℝ) (D : Op n) (l : ℕ) :=
  trace (front l D * exp (X β a (n+l))) / ((Z β a (n+l) : ℝ) : ℂ)

theorem display_diff (β : ℝ) (a : C → ℝ) (D : Op n) (l : ℕ) :
    Differentiable ℂ (fun z : ℂ => display β a (z • D) l) := by
  simp only [display_smul]
  exact (traceMoment_diff _ _).div_const _

theorem display_deriv (β : ℝ) (a : C → ℝ) (D : Op n) (l : ℕ) :
    HasDerivAt (fun z : ℂ => display β a (z • D) l) (expected β a D l) 0 := by
  simp only [display_smul]
  exact (traceMoment_deriv _ _).div_const _

variable [Nonempty C]

theorem expected_comparison {r R M : ℝ} {k m l' : ℕ} (hβ : 0 < β)
    (hn : 0 < n) (hk : 0 < k) (hm : m = k * n)
    (hl : 2*m ≤ l) (hl' : 2*m ≤ l') (hr : 0 ≤ r) (hr' : r ≤ 1)
    (he : Z β a n ^ 2 < (1+r) * Z β a (2*n))
    {D : Op m} (hR : 0 < R)
    (h : ∀ z : ℂ, ‖z‖ ≤ R →
      ‖trace (exp (X β a (m+m) + z • front m D + star z • back m (reflect D)))‖ ≤
        M * Z β a (m+m)) :
    ‖expected β a D l - expected β a D l'‖ ≤
      4 * r^(2*k) * Real.sqrt (2*M) / R := by
  rw [← ((display_deriv β a D l).fun_sub (display_deriv β a D l')).deriv]
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR
    ((display_diff _ _ _ _).sub (display_diff _ _ _ _)).diffContOnCl ?_
  intro z hz
  rw [mem_sphere,dist_zero_right] at hz
  refine (comparison hβ hn hk hm hl hl' hr hr' he (z • D)).trans ?_
  rw [insert_smul,two_mul m]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
  rw [div_le_iff₀ (Z_pos _ _ _),mul_assoc]
  exact mul_le_mul_of_nonneg_left (h z hz.le) zero_le_two

end Quench.Potts.Spatial.Slab
end
