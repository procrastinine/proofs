import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! Comparator challenge: three-halves transport in the SU(d) permutation chain.

This file imports only Mathlib. It repeats `Kpz/Headline/Defs.lean` (the finite chain, its
Hamiltonian, the correlation and the proposition `ThreeHalvesTransport`) and states the theorem
proved in `Kpz/Headline/Main.lean`, with `sorry` in place of the proof. `SwapChain.json` tells
`leanprover/comparator` to check that the project proves exactly this statement, with these
definitions and no axioms beyond the three standard ones. -/

noncomputable section
open Matrix Filter Real
open scoped Topology

namespace Kpz.Headline

/-- Configurations of a chain of `L` sites with `d` colours per site. They label the product
basis of `(ℂ^d)^{⊗L}`. -/
abbrev Config (d L : ℕ) := Fin L → Fin d

/-- The one-site matrix `o` acting on site `j` and as the identity on the other sites. -/
def siteOp {d L : ℕ} (j : Fin L) (o : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Config d L) (Config d L) ℂ :=
  fun w w' => if w' = Function.update w j (w' j) then o (w j) (w' j) else 0

/-- The permutation operator of sites `i` and `j`, `P = Σ_{a,b} E_{ab}^{(i)} E_{ba}^{(j)}`. -/
def swapSites {d L : ℕ} (i j : Fin L) : Matrix (Config d L) (Config d L) ℂ :=
  ∑ a : Fin d, ∑ b : Fin d, siteOp i (Matrix.single a b 1) * siteOp j (Matrix.single b a 1)

/-- The Hamiltonian of the open chain, `H = Σ_i P_{i,i+1}`. -/
def hamiltonian (d L : ℕ) : Matrix (Config d L) (Config d L) ℂ :=
  ∑ i : Fin L, if h : i.val + 1 < L then swapSites i ⟨i.val + 1, h⟩ else 0

/-- Heisenberg evolution `e^{itH} A e^{-itH}`. -/
def evolve {d L : ℕ} (t : ℝ) (A : Matrix (Config d L) (Config d L) ℂ) :
    Matrix (Config d L) (Config d L) ℂ :=
  NormedSpace.exp (t • (Complex.I • hamiltonian d L)) * A *
    NormedSpace.exp ((-t) • (Complex.I • hamiltonian d L))

/-- The charge `q` at site `x` of the chain on the sites `-N, …, N` (zero if `x` is outside). -/
def chargeAt {d : ℕ} (q : Matrix (Fin d) (Fin d) ℂ) (N : ℕ) (x : ℤ) :
    Matrix (Config d (2 * N + 1)) (Config d (2 * N + 1)) ℂ :=
  if h : -(N : ℤ) ≤ x ∧ x ≤ N then siteOp ⟨(x + N).toNat, by omega⟩ q else 0

/-- The infinite-temperature correlation `tr(q_x e^{itH} q_0 e^{-itH}) / (d^{2N+1} χ)` on the
chain of `2N+1` sites, normalized by the susceptibility `χ = Re tr(q²)/d`. -/
def correlation {d : ℕ} (q : Matrix (Fin d) (Fin d) ℂ) (N : ℕ) (t : ℝ) (x : ℤ) : ℂ :=
  trace (chargeAt q N x * evolve t (chargeAt q N 0)) /
    ((d : ℂ) ^ (2 * N + 1) * (((trace (q * q)).re / d : ℝ) : ℂ))

/-- **Three-halves transport in the SU(d) permutation chain**, as a statement. Let `d ≥ 2` and
let `q` be a nonzero traceless Hermitian `d × d` matrix. The normalized infinite-temperature
correlations of the open chains of `2N+1` sites converge, as `N → ∞`, to a function `c t x`
such that

* the spatial moment of order `p` grows as `t^{2p/3 + o(1)}` for every `0 < p ≤ 2`; at `p = 1`
  this moment is the variance of the charge transferred through one bond divided by `χ`, and
  at `p = 2` it is the second moment;
* the second moment divided by `t` tends to infinity, so the diffusion constant is infinite.

The limit of a sequence in `ℂ` is unique, so the first clause determines `c`. -/
def ThreeHalvesTransport : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → q ≠ 0 → trace q = 0 →
    ∃ c : ℝ → ℤ → ℝ,
      (∀ (t : ℝ) (x : ℤ), Tendsto (fun N : ℕ => correlation q N t x) atTop (𝓝 (c t x : ℂ))) ∧
      (∀ p : ℝ, 0 < p → p ≤ 2 →
        Tendsto (fun t : ℝ => log (∑' x : ℤ, |(x : ℝ)| ^ p * c t x) / log t) atTop
          (𝓝 (2 * p / 3))) ∧
      Tendsto (fun t : ℝ => (∑' x : ℤ, (x : ℝ) ^ 2 * c t x) / t) atTop atTop

theorem swap_chain_three_halves : ThreeHalvesTransport := by
  sorry

end Kpz.Headline
