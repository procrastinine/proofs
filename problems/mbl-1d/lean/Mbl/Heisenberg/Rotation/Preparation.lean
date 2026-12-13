module

public import Mbl.Heisenberg.Rotation.Grid

/-!
# Local data for rotations on longer intervals

After an initial change of basis, we use a diagonal interaction and an
error, both of bounded range on a fixed grid. The field tests can choose
the initial basis differently on different parts of the field space.
Only comparisons within a single choice are used for divisions.

The Hamiltonian in this file is in units of W. Thus a rotation that
achieves an error ε here gives an error Wε in the original units.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Finset Matrix Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

/-- A fixed radius in units of cells for all preliminary data. -/
abbrev R : ℕ := 20

abbrev Sample := ℤ → ℝ

/-- Initial diagonal and residual interactions, and the discrete data
used to select their local formulas. Indices k are cell numbers except
for the field mesh, which is indexed by physical sites. -/
structure Data (b : Grid) where
  E : ℤ → Sample → Config b.volume → ℝ
  P : ℤ → Sample → Op b.volume
  fault : ℤ → Set Sample
  mesh : ℤ → ℝ → ℕ
  tag : ℤ → Sample → ℕ

namespace Data

variable {b : Grid} (d : Data b)

def diagonal (ω : Sample) (s : Config b.volume) : ℝ := ∑ k ∈ b.cells, d.E k ω s

def perturbation (ω : Sample) : Op b.volume := ∑ k ∈ b.cells, d.P k ω

def gap (s t : Config b.volume) (ω : Sample) := d.diagonal ω s - d.diagonal ω t

def good (j k : ℤ) (ω : Sample) : Prop :=
  ∀ u ∈ b.cells, j ≤ u → u ≤ k → ω ∉ d.fault u

def same (ω ω' : Sample) : Prop :=
  (∀ i ∈ b.volume, d.mesh i (ω i) = d.mesh i (ω' i)) ∧
  ∀ k ∈ b.cells, d.tag k ω = d.tag k ω'

/-- The basis used for the preliminary conjugation preserves total
magnetization. Its action on a boundary bond enlarges the support by
at most R cells. No bound on its distance to the identity is needed. -/
def Initial (W : ℝ) (ω : Sample) : Prop :=
  ∃ U : Op b.volume, U ∈ unitary (Op b.volume) ∧ Commute U b.total ∧
    coords U ((W⁻¹ : ℝ) • H b.volume W ω) =
      realDiag (d.diagonal ω) + d.perturbation ω ∧
    ∀ (Λ : Finset ℤ) (h : b.volume ⊆ Λ),
      Supported (Finset.Icc b.x (b.x+b.B*R)) (coords (embed h U) (exchange Λ b.x)) ∧
      Supported (Finset.Icc (b.right-b.B*R+1) (b.right+1))
        (coords (embed h U) (exchange Λ b.right))

/-- A pivot is chosen close to a changed site. Changing it while keeping
the other fields fixed separates the two diagonal entries. The penalty
for changing other fields is paid only in the indicated interval. -/
def Separates (K : ℝ) (s t : Config b.volume) (i : ↥b.volume) (j k : ℤ) : Prop :=
  ∃ p : Sample → ℤ, Measurable p ∧ ∀ ω,
    d.good (j-2*R) (k+2*R) ω → p ω ∈ b.around (b.cell i) R ∧
    ∀ ω', d.good (j-2*R) (k+2*R) ω' → d.same ω ω' → p ω = p ω' →
      Real.exp (-K) * |ω (p ω)-ω' (p ω)| ≤ |d.gap s t ω - d.gap s t ω'| +
        Real.exp K * ∑ q ∈ (b.span (j-2*R) (k+2*R)).erase (p ω), |ω q-ω' q|

end Data

variable {b : Grid}

/-- T controls the cost of the preliminary exceptional events, K the
local regularity and chart counts, and Q the smallness of the interaction
left to rotate. All three are logarithmic parameters. -/
structure Prepared (d : Data b) (W T K Q : ℝ) : Prop where
  initial : ∀ ω, d.good 1 b.n ω → d.Initial W ω
  fault_local : ∀ i ∈ b.cells, MeasurableSet[localSpace field (b.around i R)] (d.fault i)
  fault_bound : ∀ i ∈ b.cells, LocalUpper field disorder (b.around i R) (d.fault i)
    (Real.exp (-30*T))
  mesh_measurable : ∀ i ∈ b.volume, Measurable (d.mesh i)
  mesh_count : ∀ i ∈ b.volume, ∀ v, (d.mesh i v : ℝ) < Real.exp K
  tag_local : ∀ i ∈ b.cells, Measurable[localSpace field (b.around i R)] (d.tag i)
  tag_count : ∀ i ∈ b.cells, ∀ ω, (d.tag i ω : ℝ) < Real.exp K
  E_local : ∀ i ∈ b.cells, ∀ s, Measurable[localSpace field (b.around i R)]
    (fun ω => d.E i ω s)
  P_local : ∀ i ∈ b.cells, Measurable[localSpace field (b.around i R)] (d.P i)
  E_support : ∀ i ∈ b.cells, ∀ ω, Supported (b.around i R) (realDiag (d.E i ω))
  P_support : ∀ i ∈ b.cells, ∀ ω, Supported (b.around i R) (d.P i ω)
  P_selfAdjoint : ∀ i ∈ b.cells, ∀ ω, IsSelfAdjoint (d.P i ω)
  P_commute : ∀ i ∈ b.cells, ∀ ω, Commute (d.P i ω) b.total
  P_bound : ∀ i ∈ b.cells, ∀ ω, ω ∉ d.fault i → ‖d.P i ω‖ ≤ Real.exp (-Q)
  regularity : ∀ i ∈ b.cells, ∀ ω ω', ω ∉ d.fault i → ω' ∉ d.fault i →
    d.same ω ω' → ∀ h : ℝ, 0 ≤ h → (∀ z ∈ b.around i R, |ω z-ω' z| ≤ h) →
      (∀ s, |d.E i ω s - d.E i ω' s| ≤ Real.exp K * h) ∧
      ‖d.P i ω - d.P i ω'‖ ≤ Real.exp (-Q) * h
  pivot : ∀ (s t : Config b.volume) (i : ↥b.volume) (j k : ℤ), s i ≠ t i →
    (∀ u : ↥b.volume, s u ≠ t u → u.val ∈ b.span j k) → d.Separates K s t i j k

end Mbl.Heisenberg.Rotation

