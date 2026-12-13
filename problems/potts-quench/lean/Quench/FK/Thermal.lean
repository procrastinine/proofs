module

public import Quench.FK.Marked
public import Quench.Potts.HeatRows
public import Quench.Potts.Column

/-!
# From random clusters on a mesh to the quantum Gibbs trace

Each strip occupies a fixed positive imaginary-time interval. Its
mesh can be rectangular or diagonal, independently of the choices for
the other strips. Refining all strips recovers the ordered Gibbs
trace of the original quantum Hamiltonian on a finite spatial ring.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK.Mesh

open Potts Matrix Filter Topology

variable {k : ℕ} {J C I : Type*}
  (s : Equiv.Perm J) {t : Fin k → ℝ} (ht : ∀ i, 0 < t i) (a : Fin k → Axis)

def refineTime (n : ℕ) : Mesh k n J where
  shift := s
  axis i _ := a i
  step i _ := t i / (n + 1 : ℕ)
  pos i _ := div_pos (ht i) (by positivity)

variable [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C] [Nonempty C]

omit [Nonempty C] in
theorem transfer_eq (n : ℕ) (i : Fin k) :
    (refineTime s ht a n).transfer C i =
      match a i with
      | .horizontal => rectangle s (t i / (n+1 : ℕ)) ^ (n+1)
      | .diagonal => T s (t i / (n+1 : ℕ)) ^ (n+1) := by
  have hl : (refineTime s ht a n).layer C i = fun _ =>
      match a i with
      | .horizontal => rectangle s (t i / (n+1 : ℕ))
      | .diagonal => T s (t i / (n+1 : ℕ)) := by
    funext l
    rw [layer]
    rfl
  rw [Mesh.transfer, hl, ringProduct_const]
  cases a i <;> rfl

theorem transfer_limit (i : Fin k) :
    Tendsto (fun n => (refineTime s ht a n).transfer C i) atTop (𝓝 (rawHeat s (t i))) := by
  simp only [transfer_eq]
  cases a i
  · exact (tendsto_add_atTop_iff_nat 1).mpr (rectangle_limit s (t i))
  · exact (tendsto_add_atTop_iff_nat 1).mpr (diagonal_limit s (t i))

theorem ratio_limit (Y : Fin k → Matrix (J → C) (J → C) ℝ) :
    Tendsto (fun n => (refineTime s ht a n).ratio Y) atTop (𝓝 (thermal s t Y)) := by
  simp only [Mesh.ratio, amplitude, mul_one]
  exact thermal_limit (s := s) (t := t) (A := fun n => (refineTime s ht a n).transfer C)
    (transfer_limit s ht a) Y

/-- Exact finite-volume quantum correlation as a limit of split tests on
the random-cluster graph. Entries of the matrices can have either sign. -/
theorem thermal_fk (hk : 0 < k) (Y : Fin k → Matrix (J → C) (J → C) ℝ) :
    Tendsto (fun n =>
      let M := refineTime s ht a n
      (M.model C).mean (periodic k n J) univ
        (fun ω => splitTest (links M.ends ω) (periodic k n J) (insertion n Y)))
      atTop (𝓝 (thermal s t Y)) := by
  exact (Mesh.ratio_limit s ht a Y).congr fun n => (refineTime s ht a n).ratio_eq hk Y

theorem diagonal_limit (hk : 0 < k) (f : Fin k → (J → C) → ℝ) :
    Tendsto (fun n =>
      ((refineTime s ht a n).model C).spinMean (periodic k n J) univ (diagonalProduct n f))
      atTop (𝓝 (thermal s t (fun i => diagonal (f i)))) := by
  exact (Mesh.ratio_limit s ht a _).congr fun n => (refineTime s ht a n).diagonal_eq hk f

theorem thermal_spins [Fintype I] (hk : 0 < k) (x : I → Fin k × J) (f : I → C → ℝ) :
    Tendsto (fun n =>
      let M := refineTime s ht a n
      (M.model C).mean (periodic k n J) univ (fun ω =>
        ∏ h : Quotient (periodic k n J ⊔ links M.ends ω),
          clusterMean (periodic k n J ⊔ links M.ends ω) (mark n ∘ x) f h))
      atTop (𝓝 (thermal s t (fun i => diagonal (marks x f i)))) := by
  exact (Mesh.ratio_limit s ht a _).congr fun n =>
    (refineTime s ht a n).spin_correlator hk x f

end Quench.FK.Mesh
