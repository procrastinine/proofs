module

public import Mbl.Localization.Blocks
public import Mbl.Localization.Polarization
public import Mbl.Localization.Family

/-!
# Exchange chains coupled to conserved degrees of freedom

Allow the onsite shifts and exchange strengths of the mobile spins to
depend on a configuration of conserved labels. The same random field
acts in every sector. An arbitrary additional diagonal interaction among
the conserved degrees of freedom shifts the levels in each sector.
This file assembles the conserved signs and eigenbasis on the full
Hilbert space, including superpositions of sector labels.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix MeasureTheory Mbl.Memory Mbl.Memory.Ising Mbl.Probability
open scoped ENNReal Matrix.Norms.L2Operator

namespace Sector

variable {I Ω : Type*} [DecidableEq I] [Fintype I] [DecidableEq Ω] [Fintype Ω]
    {p : I → ℤ} {A : Ω → Matrix I I ℝ}

/-- Observable on the mobile spins and the conserved label. -/
abbrev Operator (I Ω : Type*) := Matrix (Bits I × Ω) (Bits I × Ω) ℂ

/-- The original longitudinal spin, identical in all sectors. -/
def mobile (Ω : Type*) [DecidableEq Ω] (i : I) : Operator I Ω :=
  blockDiagonal (fun _ : Ω => siteZ i)

/-- Conditional exchange with arbitrary real shifts of the sector energies. -/
def hamiltonian (A : Ω → Matrix I I ℝ) (x : I → ℝ) (c : Ω → ℝ) : Operator I Ω :=
  Blocks.hamiltonian (fun τ => Spin.exchange (A τ + diagonal x)) c

/-- Every static observable depending solely on the label. -/
def label (I : Type*) [DecidableEq I] [Fintype I] (f : Ω → ℝ) : Operator I Ω :=
  blockDiagonal (fun τ => f τ • (1 : Spin.Operator I))

/-- A single conserved sign on the tensor product of the two systems. -/
def integral (hp : Function.Injective p) (hA : ∀ τ, (A τ).IsHermitian)
    (x : I → ℝ) (i : I) : Operator I Ω :=
  blockDiagonal (fun τ => Spin.observable hp (hA τ) x i)

/-- A unitary preserving all sector labels. -/
def basis (hp : Function.Injective p) (ha : ∀ τ, PathMatrix p (A τ))
    (hA : ∀ τ, (A τ).IsHermitian) (x : I → ℝ) : Operator I Ω :=
  blockDiagonal (fun τ => Spin.diagonalizer hp (Spin.path_diagonal (ha τ) x)
    (modeBasis (hA τ) x))

/-- Many-body energy in the basis ordered by the assigned one-particle modes. -/
def energy (hA : ∀ τ, (A τ).IsHermitian) (x : I → ℝ) (c : Ω → ℝ)
    (y : Bits I × Ω) : ℝ :=
  let U := modeBasis (hA y.2) x
  Spin.energy (fun i => U.energy (U.assignment i)) y.1 + c y.2

variable (hp : Function.Injective p) (ha : ∀ τ, PathMatrix p (A τ))
    (hA : ∀ τ, (A τ).IsHermitian) (x : I → ℝ)

/-- All quantum observables below act on the full space, without choosing
a state or a probability distribution for the conserved labels. -/
theorem basis_unitary : basis hp ha hA x ∈ unitary (Operator I Ω) :=
  Blocks.block_unitary fun τ => (Spin.diagonalizer_spec hp (Spin.path_diagonal (ha τ) x)
    (modeBasis (hA τ) x)).unitary

theorem label_commute {W : Ω → Matrix (Bits I) (Bits I) ℂ} (f : Ω → ℝ) : Commute (label I f) (blockDiagonal W) :=
  Blocks.commute fun _ => (Commute.one_left _).smul_left _

theorem basis_label (f : Ω → ℝ) : Commute (label I f) (basis hp ha hA x) :=
  label_commute f

theorem basis_number : Commute (blockDiagonal (fun _ : Ω => Spin.totalNumber I))
    (basis hp ha hA x) :=
  Blocks.commute fun τ => (Spin.diagonalizer_spec hp (Spin.path_diagonal (ha τ) x)
    (modeBasis (hA τ) x)).number

/-- The same unitary diagonalizes every shift of the sector energies. -/
theorem levels (c : Ω → ℝ) :
    coords (basis hp ha hA x) (hamiltonian A x c) = realDiag (energy hA x c) := by
  let E := fun τ =>
    let U := modeBasis (hA τ) x
    Spin.energy (fun i => U.energy (U.assignment i))
  refine Blocks.hamiltonian_levels (E := E) ?_ ?_ c
  · exact fun τ => (Spin.diagonalizer_spec hp (Spin.path_diagonal (ha τ) x)
      (modeBasis (hA τ) x)).unitary
  · exact fun τ => (Spin.diagonalizer_spec hp (Spin.path_diagonal (ha τ) x)
      (modeBasis (hA τ) x)).levels

theorem signs (i : I) :
    coords (basis hp ha hA x) (integral hp hA x i) = mobile Ω i := by
  rw [basis, integral, mobile, Blocks.block_coords]
  exact congrArg Matrix.blockDiagonal (funext fun τ =>
    (Spin.diagonalizer_spec hp (Spin.path_diagonal (ha τ) x)
      (modeBasis (hA τ) x)).sign i)

theorem integral_commute (i j : I) :
    Commute (integral hp hA x i) (integral hp hA x j) :=
  Blocks.commute fun τ => Spin.observable_commute hp (hA τ) x i j

include ha in
theorem integral_conserved (i : I) (c : Ω → ℝ) :
    Commute (hamiltonian A x c) (integral hp hA x i) :=
  Blocks.hamiltonian_commute (fun τ => Spin.dressedSpin_conserved hp
    (Spin.path_diagonal (ha τ) x) (modeBasis (hA τ) x) i) c

/-- On one common event every sector has polarized eigenvectors and
quasi-local conserved signs in the mobile spin algebra. The full system
also satisfies the operator and tracial spin-memory bounds. -/
structure Localized (hp : Function.Injective p) (ha : ∀ τ, PathMatrix p (A τ))
    (hA : ∀ τ, (A τ).IsHermitian) (x : I → ℝ) (i : I) (d : ℝ) : Prop where
  sector : ∀ τ, Spin.Polarized p (A τ + diagonal x)
    (Spin.diagonalizer hp (Spin.path_diagonal (ha τ) x) (modeBasis (hA τ) x))
    (Spin.observable hp (hA τ) x i) i d
  full : ∀ c, SpinMemory (hamiltonian A x c) (mobile Ω i)
    (integral hp hA x i) (Spin.spinError d)

theorem localized_of_modes [Nonempty Ω] {i : I} {d : ℝ}
    (hl : ∀ τ, LocalizedAt p i (modeBasis (hA τ) x) d) (hd : 0 ≤ d) (hd' : d < 1 / 17) :
    Localized hp ha hA x i d := by
  have he (τ : Ω) := (Spin.diagonalizer_spec hp (Spin.path_diagonal (ha τ) x)
    (modeBasis (hA τ) x)).polarized (Spin.path_diagonal (ha τ) x) (hl τ) hd hd'
  refine ⟨he, fun c => ?_⟩
  exact Blocks.memory (fun τ => Spin.exchange_hermitian hp (Spin.path_diagonal (ha τ) x)
    (modeBasis (hA τ) x)) (fun _ => siteZ_hermitian i) (fun _ => siteZ_sq i)
    (fun τ => (he τ).memory) c

end Sector

end Mbl.Localization
