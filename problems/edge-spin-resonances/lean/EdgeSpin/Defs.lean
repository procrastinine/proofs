import Mathlib

/-!
# Definitions: classical Ising chain, processes, local left-edge reversals

Everything a reader must check to trust the main theorems is in this file.

Conventions.
* Sites of the open chain are the natural numbers `1, 2, …, L` (as in the paper).
  Functions are defined on all of `ℕ`; values outside `1, …, L` are never used.
* A classical configuration is `s : ℕ → ℤ` with `s i = 1 ∨ s i = -1` on every site.
* A process is `α : ℕ → ℕ`; `α i` is the number of times site `i` is flipped
  (the exponent of `t_i` in the monomial `t^α`).
-/

namespace EdgeSpin

open Finset

/-- `s` is a classical spin configuration on sites `1, …, L`: `s i = ±1` for `1 ≤ i ≤ L`. -/
def IsSpinConfig (L : ℕ) (s : ℕ → ℤ) : Prop :=
  ∀ i ∈ Icc 1 L, s i = 1 ∨ s i = -1

/-- Classical Ising energy on the open chain,
`E(s) = -J ∑_{i=1}^{L-1} s_i s_{i+1} - J₂ ∑_{i=1}^{L-2} s_i s_{i+2}`. -/
def energy (J J₂ : ℝ) (L : ℕ) (s : ℕ → ℤ) : ℝ :=
  -J * ∑ i ∈ Icc 1 (L - 1), (s i : ℝ) * (s (i + 1) : ℝ)
    - J₂ * ∑ i ∈ Icc 1 (L - 2), (s i : ℝ) * (s (i + 2) : ℝ)

/-- `s^F`: the configuration `s` with the spins on the sites of `F` reversed. -/
def flipAt (F : Finset ℕ) (s : ℕ → ℤ) : ℕ → ℤ :=
  fun i => if i ∈ F then -s i else s i

/-- Degree of a process: `n = ∑_{i=1}^{L} α_i`. -/
def degree (L : ℕ) (α : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Icc 1 L, α i

/-- Touched set `A = {i ∈ {1,…,L} : α_i > 0}`. -/
def touched (L : ℕ) (α : ℕ → ℕ) : Finset ℕ :=
  (Icc 1 L).filter (fun i => 0 < α i)

/-- Net flip set `F = {i ∈ {1,…,L} : α_i odd}`. -/
def netFlips (L : ℕ) (α : ℕ → ℕ) : Finset ℕ :=
  (Icc 1 L).filter (fun i => Odd (α i))

/-- Connected process: if `i < j` are touched sites with no touched site strictly between
them (i.e. they are consecutive elements of `A` in increasing order), then `j - i ≤ 2`. -/
def IsConnected (L : ℕ) (α : ℕ → ℕ) : Prop :=
  ∀ i ∈ touched L α, ∀ j ∈ touched L α, i < j →
    (∀ k ∈ touched L α, ¬ (i < k ∧ k < j)) → j ≤ i + 2

/-- Local left-edge reversal: site `1` is a net flip, and every net flip `i` has two sites
`i + 1, i + 2` to its right inside the chain (the two-site buffer `max F ≤ L - 2`). -/
def IsLocalLeftEdgeReversal (L : ℕ) (α : ℕ → ℕ) : Prop :=
  1 ∈ netFlips L α ∧ ∀ i ∈ netFlips L α, i + 2 ≤ L

/-- The manuscript's form of the buffer: two sites to the right of `max A` inside the chain.
It implies `IsLocalLeftEdgeReversal`, and is equivalent to it when every `α_i ∈ {0, 1}`
(`EdgeSpin.isLocalLeftEdgeReversal_of_touched`, `EdgeSpin.touchedBuffer_of_01`). -/
def IsLocalLeftEdgeReversalTouched (L : ℕ) (α : ℕ → ℕ) : Prop :=
  1 ∈ netFlips L α ∧ ∀ i ∈ touched L α, i + 2 ≤ L

/-- The optimal order `K = max {q, ⌈(|p| + q) / 2⌉}`; for natural numbers
`⌈m / 2⌉ = (m + 1) / 2` (natural-number division). -/
def K (p : ℤ) (q : ℕ) : ℕ :=
  max q ((p.natAbs + q + 1) / 2)

end EdgeSpin
