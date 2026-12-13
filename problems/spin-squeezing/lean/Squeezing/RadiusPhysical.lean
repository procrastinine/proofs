module

public import Squeezing.RadiusCellSpin

@[expose] public section

/-!
# The spin Hamiltonian and the collective detector in cell coordinates
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

namespace Cells
open GraphEnergy.Torus (Point step step_neg interval interval_size point_card)
variable {D L s M R n u k : ℕ}


variable (e : Fin N ≃ Sites D L s)

theorem cell_total (S : Single) : ∑ x, cellSpin e S x = halfSpin N S := by
  rw [site_sum,←Equiv.sum_comp e.symm (site S),Fintype.sum_prod_type]
  rfl

theorem total_x : ∑ x, cellSpin e X x = jx N := (cell_total e X).trans (x_halfSpin _).symm

theorem total_y : ∑ x, cellSpin e Y x = jy N := (cell_total e Y).trans (y_halfSpin _).symm

theorem total_z : ∑ x, cellSpin e Z x = jz N := (cell_total e Z).trans (z_halfSpin _).symm

theorem cell_polarized (x : Point D L) :
    cellSpin e X x (plusX N) = ((s:ℂ)/2) • plusX N := by
  have hx (i : Fin N) : site X i (plusX N) = (1/2:ℂ) • plusX N := by
    rw [←ket_up,site,smul_apply,MeanField.x_ket]
    simp [ThermalQuench.sgn]
  rw [cellSpin,sum_apply]
  simp only [hx,← Finset.sum_smul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  module

variable [NeZero D] [NeZero L] [NeZero s]

def edgeScale (D s : ℕ) : ℂ := (((2:ℝ)*D*s)⁻¹:ℝ)

theorem neighbor_field (S : Single) (i : Fin N) :
    field (neighborBonds e) S i =
      edgeScale D s • ∑ a, cellSpin e S ((e i).1 + direction a L) := by
  have hs (g : Fin D × Bool → ℂ) (B : Op N) : (∑ a, g a) • B = ∑ a, g a • B := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [smul_apply,sum_apply,Finset.sum_smul]
  simp only [field,row,neighbor_bond,Complex.ofReal_sum,hs]
  rw [Finset.sum_comm,Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [←Equiv.sum_comp e.symm (fun j =>
    ((if (e i).1 + direction a L = (e j).1 then ((2:ℝ)*D*s)⁻¹ else 0:ℝ):ℂ) • site S j),
    Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single ((e i).1 + direction a L)]
  · simp only [ite_true,edgeScale,cellSpin,Finset.smul_sum]
  · intro x _ hx
    simp [hx.symm]
    exact Finset.sum_eq_zero fun _ _ => by module
  simp

theorem neighbor_component (S : Single) :
    component S (neighborBonds e) =
      edgeScale D s • ∑ x, ∑ a, cellSpin e S x * cellSpin e S (x + direction a L) := by
  have he : component S (neighborBonds e) = ∑ i, site S i * field (neighborBonds e) S i :=
    pair_eq (neighborBonds e) (site S) (site S)
  rw [he,←Equiv.sum_comp e.symm (fun i => site S i * field (neighborBonds e) S i),
    Fintype.sum_prod_type,Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [neighbor_field,Equiv.apply_symm_apply,GibbsSymmetry.mul_scalar,
    ←Finset.smul_sum,←Finset.sum_mul,←Finset.mul_sum,cellSpin]

def edge (x y : Point D L) (Δ : ℝ) :=
  cellSpin e X x * cellSpin e X y + cellSpin e Y x * cellSpin e Y y +
    (Δ:ℂ) • (cellSpin e Z x * cellSpin e Z y)

/-- The sum is over oriented nearest-neighbour edges, so each physical
bond appears twice. -/
theorem nearest_hamiltonian (Δ : ℝ) :
    H (neighborBonds e) Δ =
      -((((1/2:ℝ):ℂ) * edgeScale D s) •
        ∑ x, ∑ a, edge e x (x + direction a L) Δ) := by
  rw [H,GraphDynamics.xxz,zero_sub,V,one_smul,component_scale,neighbor_component,
    neighbor_component,neighbor_component]
  simp only [edge,Finset.sum_add_distrib,←Finset.smul_sum]
  module

end Cells
end Squeezing.Radius
