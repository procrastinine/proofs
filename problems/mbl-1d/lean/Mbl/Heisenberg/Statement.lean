module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.Interval
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Theorem 1.1 for the random-field Heisenberg chain

This statement uses only Mathlib. In each thermodynamic limit the
finite subsets of ℤ are ordered by inclusion. Consequently, the limit
also holds along any increasing exhaustion by open intervals.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Matrix MeasureTheory Filter
open scoped Topology Matrix.Norms.L2Operator

namespace Experiment

abbrev Fields := ℤ → ℝ
abbrev State (Λ : Finset ℤ) := ↥Λ → Bool
abbrev Operator (Λ : Finset ℤ) := Matrix (State Λ) (State Λ) ℂ

/-- Independent fields, each uniform on [−1,1]. -/
def law : Measure Fields :=
  Measure.infinitePi fun _ : ℤ =>
    ENNReal.ofReal (1/2) • (volume.restrict (Set.Icc (-1 : ℝ) 1))

/-- True is spin up. The eigenvalues of the Pauli matrix are ±1. -/
def pauli (Λ : Finset ℤ) (j : ℤ) : Operator Λ :=
  if h : j ∈ Λ then diagonal fun s : State Λ => if s ⟨j,h⟩ then 1 else -1
  else 0

/-- The exchange on a bond is Sᵢ · Sᵢ₊₁ = swap/2 − 1/4. Only
bonds with both ends in the sample enter the open-chain Hamiltonian. -/
def bond (Λ : Finset ℤ) (i : ℤ) : Operator Λ :=
  if h : i ∈ Λ ∧ i+1 ∈ Λ then
    let p := Equiv.swap (⟨i,h.1⟩ : ↥Λ) ⟨i+1,h.2⟩
    (1/2:ℂ) • Matrix.of (fun s r : State Λ => if s ∘ p = r then (1:ℂ) else 0)
      - (1/4:ℂ) • (1 : Operator Λ)
  else 0

def hamiltonian (Λ : Finset ℤ) (W : ℝ) (ω : Fields) : Operator Λ :=
  ∑ i ∈ Λ, (bond Λ i + ((W * ω i / 2 : ℝ) : ℂ) • pauli Λ i)

def evolution {Λ : Finset ℤ} (H A : Operator Λ) (t : ℝ) : Operator Λ :=
  let U := NormedSpace.exp (t • (Complex.I • H))
  U * A * star U

/-- The trace of the response at r to polarizing site zero. -/
def correlation (Λ : Finset ℤ) (W : ℝ) (ω : Fields) (r : ℤ) (t : ℝ) : ℂ :=
  trace (pauli Λ 0 * evolution (hamiltonian Λ W ω) (pauli Λ r) t) /
    (Fintype.card (State Λ) : ℂ)

/-- First take the limit of the spin response at fixed t, then
average the fields. The signed profile sums to one. -/
def Spreading (W ζ : ℝ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ t : ℝ, ∃ C : ℤ → ℝ,
    (∀ r : ℤ, ∃ f : Fields → ℝ, Integrable f law ∧
      (∀ ω, Tendsto (fun Λ => correlation Λ W ω r t) atTop (𝓝 (f ω : ℂ))) ∧
      C r = ∫ ω, f ω ∂law) ∧
    HasSum C 1 ∧ Summable (fun r : ℤ => |(r:ℝ)^2 * C r|) ∧
    (∑' r : ℤ, (r:ℝ)^2 * C r) ∈ Set.Icc 0 (D * (1+|t|)^ζ)

open scoped Classical in
/-- The initial wall is up through site x and down to its right.
The event A specifies the allowed counts of down spins on the left. -/
def probability (Λ : Finset ℤ) (W : ℝ) (ω : Fields) (x : ℤ) (t : ℝ) (A : Set ℕ) : ℝ :=
  let initial : State Λ := fun i => decide (i.val ≤ x)
  let down := fun s : State Λ => ∑ i : ↥Λ, if i.val ≤ x ∧ s i = false then 1 else 0
  let U := NormedSpace.exp ((-t) • (Complex.I • hamiltonian Λ W ω))
  ∑ s, if down s ∈ A then Complex.normSq (U s initial) else 0

/-- A single random prefactor controls all times and all volumes at
the chosen cut. On the infinite line the probability law is the limit
of the Born laws, uniformly over events at each fixed time. -/
def Wall (W ζ : ℝ) : Prop :=
  ∀ x : ℤ, ∃ K : Fields → ℝ, Measurable K ∧ (∀ ω, 0 < K ω) ∧
    (∃ a : ℝ, 0 < a ∧ Integrable (fun ω => Real.exp (a * K ω)) law) ∧
    ∀ᵐ ω ∂law, ∀ t : ℝ, ∃ μ : Measure ℕ, IsProbabilityMeasure μ ∧
      TendstoUniformly (fun Λ => probability Λ W ω x t) μ.real atTop ∧
      ∀ u : ℝ, 0 ≤ u →
        let A := {n : ℕ | K ω * (1+|t|)^ζ + u ≤ (n:ℝ)}
        (∀ l r : ℤ, l ≤ x → x+1 ≤ r →
          probability (Finset.Icc l r) W ω x t A ≤ 2 * Real.exp (-u)) ∧
        μ.real A ≤ 2 * Real.exp (-u)

def gibbs {Λ : Finset ℤ} (H : Operator Λ) (β : ℝ) (A : Operator Λ) : ℂ :=
  trace (NormedSpace.exp ((-β) • H) * A) / trace (NormedSpace.exp ((-β) • H))

/-- The real part of the connected autocorrelation of Z at the origin. -/
def connected (Λ : Finset ℤ) (W : ℝ) (ω : Fields) (β t : ℝ) : ℝ :=
  let H := hamiltonian Λ W ω
  let Y := pauli Λ 0 - (gibbs H β (pauli Λ 0)).re • (1 : Operator Λ)
  (gibbs H β (Y * evolution H Y t)).re

/-- At each fixed finite inverse temperature the infinite-volume
correlation is obtained before taking the triangular time average. -/
def Memory (W ζ : ℝ) : Prop :=
  ∀ β : ℝ, ∀ᵐ ω ∂law, ∃ f : ℝ → ℝ, Continuous f ∧
    TendstoLocallyUniformly (fun Λ => connected Λ W ω β) f atTop ∧
    ∃ B : ℝ, 0 < B ∧ ∀ T : ℝ, 1 ≤ T →
      B * T^(-ζ) ≤ ∫ t in (0:ℝ)..T, 2 * (T-t) / T^2 * f t

def Conclusions (W ζ : ℝ) : Prop :=
  Spreading W ζ ∧ Wall W ζ ∧ Memory W ζ

end Experiment

def exponent (c W : ℝ) : ℝ := Real.exp (-c * Real.log W * Real.log (Real.log W))

/-- Theorem 1.1. The absolute constant is independent of the strength of
the disorder, which is fixed before taking volume or time limits. -/
def HeisenbergSubdiffusion : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ W : ℝ in atTop, Experiment.Conclusions W (exponent c W)

end Mbl.Heisenberg
