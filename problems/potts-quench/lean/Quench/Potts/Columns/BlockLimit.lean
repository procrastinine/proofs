module

public import Quench.Potts.Columns.BlockDerivative
public import Quench.Potts.Columns.ArcReading

/-!
# Two-volume transfer comparison for quantum Gibbs perturbations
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


open Kubo NormedSpace
open scoped Matrix.Norms.Operator

def X (β : ℝ) (a : C → ℝ) (n : ℕ) := embed (Ω n) (core β a n)

def Z (β : ℝ) (a : C → ℝ) (n : ℕ) := massTrace (X β a n)

def insert (β : ℝ) (a : C → ℝ) (D : Op n) (E : Op l) :=
  trace (exp (X β a (n+l) + join D (1 : Op l) + join (1 : Op n) E))

def display (β : ℝ) (a : C → ℝ) (D : Op n) (l : ℕ) :=
  insert β a D (0 : Op l) / ((Z β a (n+l) : ℝ) : ℂ)

theorem X_hermitian (β : ℝ) (a : C → ℝ) (n : ℕ) : (X β a n).IsHermitian := by
  rw [X,core,map_add]
  exact (Arcs.base_hermitian _ _ _).add (diagonal_hermitian _)

variable [Nonempty C]

theorem Z_pos (β : ℝ) (a : C → ℝ) (n : ℕ) : 0 < Z β a n :=
  massTrace_pos (X_hermitian β a n)

omit [Fintype C] [DecidableEq C] [Nonempty C] in
private theorem product_trace {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {f : ℝ → Matrix I I ℂ} {B : Matrix I I ℂ} (h₀ : f 0 = 1)
    (h : ∀ x y, HasDerivAt (fun d => f d x y) (B x y) 0) :
    Tendsto (fun p : ℕ => trace (f (p:ℝ)⁻¹ ^ p)) atTop (𝓝 (trace (exp B))) := by
  have ht : Tendsto (fun p : ℕ => f (p:ℝ)⁻¹ ^ p) atTop (𝓝 (exp B)) := by
    refine product_limit (x := fun p : ℕ => f (p:ℝ)⁻¹) ?_
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    simpa only [h₀,Matrix.smul_apply,Matrix.sub_apply] using sampled_slope (h i j)
  exact (traceLinearMap I ℂ ℂ).toContinuousLinearMap.continuous.continuousAt.tendsto.comp ht

theorem bare_limit (β : ℝ) (a : C → ℝ) (n : ℕ) :
    Tendsto (bareMesh β a n) atTop (𝓝 (Z β a n)) :=
  Complex.continuous_re.continuousAt.tendsto.comp
    (product_trace (plain_zero β a n) (plain_deriv β a))

theorem marked_limit (β : ℝ) (a : C → ℝ) (D : Op n) (E : Op l) :
    Tendsto (markedMesh β a D E) atTop (𝓝 (insert β a D E)) :=
  product_trace (joint_zero β a D E) (joint_deriv β a D E)

theorem display_limit (β : ℝ) (a : C → ℝ) (D : Op n) (l : ℕ) :
    Tendsto (meshRatio β a D l) atTop (𝓝 (display β a D l)) :=
  (marked_limit β a D (0 : Op l)).div (bare_limit β a (n+l)).ofReal
    (by exact_mod_cast (Z_pos β a (n+l)).ne')

theorem comparison {r : ℝ} {k m l' : ℕ} (hβ : 0 < β)
    (hn : 0 < n) (hk : 0 < k) (hm : m = k * n)
    (hl : 2*m ≤ l) (hl' : 2*m ≤ l') (hr : 0 ≤ r) (hr' : r ≤ 1)
    (he : Z β a n ^ 2 < (1+r) * Z β a (2*n)) (D : Op m) :
    ‖display β a D l - display β a D l'‖ ≤
      4 * r^(2*k) * Real.sqrt (2 * ‖insert β a D (reflect D)‖ / Z β a (2*m)) := by
  have h₁ := ((display_limit β a D l).sub (display_limit β a D l')).norm
  have h₂ := (((((marked_limit β a D (reflect D)).norm.const_mul 2).div
    (bare_limit β a (2*m)) (Z_pos β a (2*m)).ne')).sqrt).const_mul (4*r^(2*k))
  refine le_of_tendsto_of_tendsto h₁ h₂ ?_
  have h₃ := (bare_limit β a n).eventually (lt_mem_nhds (Z_pos β a n))
  have h₄ := ((bare_limit β a n).pow 2).eventually_lt
    ((bare_limit β a (2*n)).const_mul (1+r)) he
  filter_upwards [h₃,h₄,eventually_gt_atTop 0] with p ha hb hp
  exact mesh_cut hβ hp hn hk hm hl hl' hr hr' ha hb.le D

end Quench.Potts.Spatial.Slab
end
