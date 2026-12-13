module

public import Quench.FK.Trace

/-!
# Marked spins on a finite time mesh

A diagonal matrix identifies the two colours at each site of the cut
where it is inserted. After closing every cut, the marks can be at
arbitrary sites and can share a row or a site.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK.Mesh

open Potts Matrix
variable {k n : ℕ} {J C I : Type*} [Fintype J] [DecidableEq C]

/-- Vertex at the end of the specified strip and spatial position. -/
def mark (n : ℕ) (x : Fin k × J) : Vertex k n J := (x.1,Fin.last (n+1),x.2)

def diagonalProduct (n : ℕ) (f : Fin k → (J → C) → ℝ) (c : Vertex k n J → C) :=
  ∏ i, f i (fun j => c (mark n (i,j)))

theorem insertion_diagonal (f : Fin k → (J → C) → ℝ) (c : Vertex k n J → C) :
    insertion n (fun i => diagonal (f i)) c =
      if periodic k n J ≤ Setoid.ker c then diagonalProduct n f c else 0 := by
  have h (u : (J → C) → ℝ) (a b : J → C) :
      diagonal u a b = u a * (1 : Matrix (J → C) (J → C) ℝ) a b := by
    simp [Matrix.diagonal_apply, Matrix.one_apply, mul_ite]
  have he : insertion n (fun i => diagonal (f i)) c =
      diagonalProduct n f c * insertion n (fun _ => 1) c := by
    simp only [insertion, cutValue, tensor, h, prod_mul_distrib]
    rfl
  rw [he, insertion_id, mul_ite, mul_one, mul_zero]

variable [Fintype C] [Nonempty C] [DecidableEq J]
  (M : Mesh k n J)

theorem diagonal_eq (hk : 0 < k) (f : Fin k → (J → C) → ℝ) :
    M.ratio (fun i => diagonal (f i)) =
      (M.model C).spinMean (periodic k n J) univ (diagonalProduct n f) := by
  have he := Model.impose (M.model C) ⊥ univ (periodic k n J) (diagonalProduct n f)
  simp only [bot_sup_eq] at he
  rw [ratio, M.amplitude_eq hk, M.amplitude_id hk, mul_div_mul_left _ _ M.scale_pos.ne',
    Model.spinMean, Model.spin_partition (C := C) _ _ _ rfl, ← he]
  exact congrArg (· / _) (congrArg ((M.model C).spinTotal ⊥ univ)
    (funext (insertion_diagonal f)))

variable [Fintype I]

/-- A product of one-spin tests at the specified spatial and temporal positions. -/
def marks (x : I → Fin k × J) (f : I → C → ℝ) (i : Fin k) (a : J → C) :=
  ∏ u, if (x u).1 = i then f u (a (x u).2) else 1

omit [DecidableEq J] [Fintype J] [Fintype C] [Nonempty C] [DecidableEq C] in
theorem marks_eq (x : I → Fin k × J) (f : I → C → ℝ) (c : Vertex k n J → C) :
    diagonalProduct n (marks x f) c = ∏ u, f u (c (mark n (x u))) := by
  unfold diagonalProduct marks
  rw [prod_comm]
  simp [mark]

theorem spin_correlator (hk : 0 < k) (x : I → Fin k × J) (f : I → C → ℝ) :
    M.ratio (fun i => diagonal (marks x f i)) =
      (M.model C).mean (periodic k n J) univ (fun ω =>
        ∏ h : Quotient (periodic k n J ⊔ links M.ends ω),
          clusterMean (periodic k n J ⊔ links M.ends ω) (mark n ∘ x) f h) := by
  rw [M.diagonal_eq hk, funext (marks_eq x f)]
  exact Model.spin_product _ _ _ rfl (mark n ∘ x) f

end Quench.FK.Mesh
