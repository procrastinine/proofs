import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! The singlet-projector chain in elementary terms (def:singlet, ms l.1998; thm:singlet-bond,
ms l.2101).

This file imports only Mathlib. It defines the open chain of `2n` sites with `d` colours per
site, the Hamiltonian `H = Σ_x h_{x,x+1}` whose bond term is the rank-one operator `h = |s⟩⟨s|`
built from a unitary matrix `J`, the charge of the left half of the chain for a one-site matrix
`X`, and the infinite-temperature variance of the charge transferred through the middle bond in
time `t`. The diffusive scaling of this variance is stated as the proposition
`SingletBondDiffusive`. `Kpz.Singlet.Main` proves it. -/

noncomputable section
open Matrix Filter Real
open scoped Topology

namespace Kpz.Singlet

/-- Configurations of a chain of `L` sites with `d` colours per site. They label the product
basis of `(ℂ^d)^{⊗L}`. -/
abbrev Config (d L : ℕ) := Fin L → Fin d

/-- The one-site matrix `o` acting on site `j` and as the identity on the other sites. -/
def siteOp {d L : ℕ} (j : Fin L) (o : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Config d L) (Config d L) ℂ :=
  fun w w' => if w' = Function.update w j (w' j) then o (w j) (w' j) else 0

/-- The bond term `h = |s⟩⟨s|` on the sites `i`, `j`, where `s = Σ_{a,b} (Jᴴ)_{ab} |a b⟩`
(def:singlet, ms l.2005). Its matrix element between the basis states `w`, `w'` is
`s(w_i,w_j) · conj s(w'_i,w'_j)` if `w` and `w'` agree away from `i`, `j`, and zero otherwise. -/
def singletBond {d L : ℕ} (J : Matrix (Fin d) (Fin d) ℂ) (i j : Fin L) :
    Matrix (Config d L) (Config d L) ℂ :=
  fun w w' => if ∀ k, k ≠ i → k ≠ j → w k = w' k then
    Jᴴ (w i) (w j) * star (Jᴴ (w' i) (w' j)) else 0

/-- The Hamiltonian of the open chain, `H = Σ_i h_{i,i+1}`. -/
def hamiltonian {d : ℕ} (J : Matrix (Fin d) (Fin d) ℂ) (L : ℕ) :
    Matrix (Config d L) (Config d L) ℂ :=
  ∑ i : Fin L, if h : i.val + 1 < L then singletBond J i ⟨i.val + 1, h⟩ else 0

/-- Heisenberg evolution `e^{itH} A e^{-itH}`. -/
def evolve {d L : ℕ} (J : Matrix (Fin d) (Fin d) ℂ) (t : ℝ)
    (A : Matrix (Config d L) (Config d L) ℂ) : Matrix (Config d L) (Config d L) ℂ :=
  NormedSpace.exp (t • (Complex.I • hamiltonian J L)) * A *
    NormedSpace.exp ((-t) • (Complex.I • hamiltonian J L))

/-- The charge of the left half of the chain of `2n` sites, `Q_L = Σ_{i<n} X_i`. -/
def leftCharge {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    Matrix (Config d (2 * n)) (Config d (2 * n)) ℂ :=
  ∑ i : Fin (2 * n), if i.val < n then siteOp i X else 0

/-- The variance of the charge transferred through the middle bond of the open chain of `2n`
sites in time `t`, at infinite temperature: the normalized trace of
`(Q_L - e^{itH} Q_L e^{-itH})²` (ms l.2111). -/
def transferVariance {d : ℕ} (J X : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (t : ℝ) : ℝ :=
  (trace ((leftCharge X n - evolve J t (leftCharge X n)) *
    (leftCharge X n - evolve J t (leftCharge X n)))).re / (d : ℝ) ^ (2 * n)

/-- The susceptibility `χ = tr(X²)/d` of a one-site charge. -/
def susceptibility {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (trace (X * X)).re / d

/-- **Diffusive scaling of the transfer variance in the singlet-projector chain**
(thm:singlet-bond, ms l.2101), as a statement.

Let `d ≥ 3`. There are constants `0 < c`, `0 < C`, `0 < A`, `0 < t₀` depending only on `d` such
that for every unitary `J` and every Hermitian `X` with `Xᵀ J = - J X` (the infinitesimal form of
invariance of the bilinear form `x ↦ xᵀ J y`; every Noether charge of def:singlet has this
property), with `χ = tr(X²)/d`:

* on every open chain of `2n` sites with `n ≥ A (1 + |t|)`, the transfer variance through the
  middle bond is at most `C χ √(1+|t|)`, and at least `c χ √|t|` when `|t| ≥ t₀`;
* the transfer variance converges as `n → ∞`, and the limit `V t` obeys the same two bounds.

The limit of a sequence of real numbers is unique, so the second clause determines `V`. -/
def SingletBondDiffusive : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ c C A t₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < A ∧ 0 < t₀ ∧
    ∀ J X : Matrix (Fin d) (Fin d) ℂ, J ∈ unitaryGroup (Fin d) ℂ → Xᴴ = X →
      Xᵀ * J = -(J * X) →
      (∀ (t : ℝ) (n : ℕ), A * (1 + |t|) ≤ n →
        transferVariance J X n t ≤ C * susceptibility X * √(1 + |t|) ∧
        (t₀ ≤ |t| → c * susceptibility X * √|t| ≤ transferVariance J X n t)) ∧
      ∃ V : ℝ → ℝ,
        (∀ t : ℝ, Tendsto (fun n : ℕ => transferVariance J X n t) atTop (𝓝 (V t))) ∧
        ∀ t : ℝ, V t ≤ C * susceptibility X * √(1 + |t|) ∧
          (t₀ ≤ |t| → c * susceptibility X * √|t| ≤ V t)

end Kpz.Singlet
