module

public import Squeezing.GraphEnergyClippedSinglet

@[expose] public section

/-!
# From matrix elements on qubits to the Fourier estimate

A labeling by a finite abelian group defines a translation-invariant
coupling matrix. The exchange cost below is the sum of the actual
singlet probabilities on the weighted bonds.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset
open scoped ComplexConjugate

variable {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
open scoped Classical
variable {A : Mode Γ → ℝ} {E g μ : ℝ}
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture
open GraphSpin.Sparse (axial)
open scoped InnerProductSpace

variable {N : ℕ} {v : Space N} {i j : Fin N}

namespace Walk
variable (p : Walk Γ)


def matrix (q : Fin N ≃ Γ) : Mat N :=
  Matrix.of fun i j => p.w (q j-q i)

theorem matrix_apply (q : Fin N ≃ Γ) (i j : Fin N) :
    p.matrix q i j = p.w (q j-q i) := rfl

theorem matrix_nonneg (q : Fin N ≃ Γ) (i j : Fin N) : 0 ≤ p.matrix q i j :=
  p.nonneg _

theorem matrix_diag (q : Fin N ≃ Γ) (i : Fin N) : p.matrix q i i = 0 := by
  rw [matrix_apply,sub_self,p.zero]

theorem matrix_rows (q : Fin N ≃ Γ) (i : Fin N) : ∑ j, p.matrix q i j = 1 :=
  (Fintype.sum_equiv (q.trans (Equiv.subRight (q i))) _ p.w (fun _ => rfl)).trans p.total

theorem matrix_sum (q : Fin N ≃ Γ) (f : Fin N → Fin N → ℝ) :
    (∑ i, ∑ j, p.matrix q i j * f i j) =
      ∑ e, p.w e * ∑ i, f (q.symm i) (q.symm (i+e)) := by
  simp only [Finset.mul_sum]
  rw [sum_comm (f:=fun (e i : Γ) => p.w e * f (q.symm i) (q.symm (i+e)))]
  refine Fintype.sum_equiv q _ _ fun i => ?_
  refine Fintype.sum_equiv (q.trans (Equiv.subRight (q i))) _ _ fun j => ?_
  simp [matrix_apply,add_comm (q i)]

theorem estimate (q : Fin N ≃ Γ) (hv : ‖v‖ = 1) :
    p.Estimate (structureFactor q v) (Radius.singletCost (p.matrix q) v) := by
  rw [Radius.singletCost,p.matrix_sum q (fun i j => (Radius.separation v i j)^2)]
  apply p.of_edges (law_nonneg v) (law_total hv) (spins_sq q) (fun _ _ => sq_nonneg _)
  intro e i h
  apply odd_bound
  intro x
  rw [spins_swap,switched_test]

omit [AddCommGroup Γ] in
theorem volume_eq (q : Fin N ≃ Γ) : volume Γ = N := by
  simp only [volume,←Fintype.card_congr q,Fintype.card_fin]

theorem state_residual (q : Fin N ≃ Γ) (hv : ‖v‖ = 1) :
    let A := structureFactor q v
    ∑ k, p.rate k * (p.mixture A k - A k)^2/(4*A k+2) ≤ Radius.singletCost (p.matrix q) v :=
  p.residual (p.estimate q hv)

end Walk


end Squeezing.GraphEnergy.Clipped
