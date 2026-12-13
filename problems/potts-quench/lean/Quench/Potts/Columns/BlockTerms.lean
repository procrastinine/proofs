module

public import Quench.Potts.Columns.BlockAlgebra
public import Quench.Kubo.SpinCone
public import Quench.Potts.RowDifferential

/-!
# Local terms and the two rings after a spatial cut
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

open Kubo Kubo.Locality NormedSpace
open scoped Matrix.Norms.L2Operator

private theorem diag_entry (d : (Ω n) → ℝ) (x y : Ω n) :
    embed (Ω n) (Matrix.diagonal d) x y = d x * (1 : Op n) x y := by
  by_cases h : x = y <;> simp [embed_apply,h,Matrix.one_apply]

theorem front_diagonal (l : ℕ) (d : (Ω n) → ℝ) :
    front l (embed (Ω n) (Matrix.diagonal d)) =
      embed (Ω (n+l)) (Matrix.diagonal fun x => d (fun i => x (i.castAdd l))) := by
  ext x y
  rw [diag_entry, ← split_one (C := C) n l,front,join,join,of_apply,of_apply,diag_entry,mul_assoc]

theorem back_diagonal (n : ℕ) (d : (Ω l) → ℝ) :
    back n (embed (Ω l) (Matrix.diagonal d)) =
      embed (Ω (n+l)) (Matrix.diagonal fun x => d (fun i => x (i.natAdd n))) := by
  ext x y
  rw [diag_entry, ← split_one (C := C) n l,back,join,join,of_apply,of_apply,diag_entry,mul_left_comm]

variable (C) in
theorem front_edge (l : ℕ) (i j : Fin n) :
    front l (edge C i j) = edge C (i.castAdd l) (j.castAdd l) := front_diagonal _ _

variable (C) in
theorem back_edge (n : ℕ) (i j : Fin l) :
    back n (edge C i j) = edge C (i.natAdd n) (j.natAdd n) := back_diagonal _ _

theorem front_spin (f : C → ℝ) (l : ℕ) (i : Fin n) :
    front l (embed (Ω n) (Twist.site i f)) =
      embed (Ω (n+l)) (Twist.site (i.castAdd l) f) := front_diagonal _ _

omit [Fintype C] [DecidableEq C] in
theorem blocks_ne (i : Fin n) (j : Fin l) : i.castAdd l ≠ j.natAdd n := by
  simp only [Ne,Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd]
  omega

variable (C) in
theorem front_flip (l : ℕ) (i : Fin n) :
    front l (flip C i) = flip C (i.castAdd l) := by
  ext x y
  simp only [front,join,of_apply,Locality.flip,embed_apply,Matrix.map_apply,recolour_prod]
  rw [Fin.prod_univ_add (f := fun j => if j = i.castAdd l then 1 else δ (y j) (x j))]
  have he (j : Fin l) := (blocks_ne i j).symm
  simp only [Fin.castAdd_inj,ite_eq_right (he _),Complex.ofReal_mul]
  have hh (x y : Ω l) : ((∏ j, δ (y j) (x j) : ℝ) : ℂ) = (1 : Op l) x y := by
    rw [prod_delta]
    by_cases h : x = y <;> simp [h,δ,Matrix.one_apply]
  rw [hh (fun j => x (j.natAdd n)) (fun j => y (j.natAdd n))]

variable (C) in
theorem back_flip (n : ℕ) (i : Fin l) :
    back n (flip C i) = flip C (i.natAdd n) := by
  ext x y
  simp only [back,join,of_apply,Locality.flip,embed_apply,Matrix.map_apply,recolour_prod]
  rw [Fin.prod_univ_add (f := fun j => if j = i.natAdd n then 1 else δ (y j) (x j))]
  simp only [Fin.natAdd_inj,ite_eq_right (blocks_ne _ i),Complex.ofReal_mul]
  have hh (x y : Ω n) : ((∏ j, δ (y j) (x j) : ℝ) : ℂ) = (1 : Op n) x y := by
    rw [prod_delta]
    by_cases h : x = y <;> simp [h,δ,Matrix.one_apply]
  rw [hh (fun j => x (j.castAdd l)) (fun j => y (j.castAdd l))]

variable (C) in
theorem hamiltonian_parts (n : ℕ) :
    hamiltonian C n =
      (2*n:ℝ) • (1 : Op n) - ((∑ i : Fin n, flip C i) + ∑ i, edge C i (finRotate n i)) := by
  rw [hamiltonian_eq,Fintype.sum_sum_type]
  rfl

end Quench.Potts.Spatial.Slab
end
