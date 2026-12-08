# What the Lean library `EdgeSpin` states

This file explains, in plain terms, each definition and theorem of the Lean library `EdgeSpin`,
which formalizes Theorem A ("Selection rule and order") of the manuscript in
[`../manuscript`](../manuscript). The theorem is stated in the manuscript's section "Setting
and results" and proved in the section "The classical selection rule and the order", whose
lemmas and proposition are formalized as well (one of them by a different route). To read the
theorem statements, you need nothing but the definitions, which are all in
`EdgeSpin/Defs.lean`. How far each numbered theorem, proposition, lemma and corollary of the
manuscript is formalized (proved, partly proved, proved by a different route, or not at all) is
recorded in `formalization.yaml`.

## Conventions

- Sites are the natural numbers `1, …, L`, as in the paper. Functions are defined on all of
  `ℕ`; their values at `0` and beyond `L` never enter any definition below.
- `Icc 1 n` is the finite set `{1, …, n}`. `L - 1` and `L - 2` are natural-number subtraction
  (truncated at 0); for `L ≤ 2` the corresponding sums are empty, which is the correct count of
  bonds.
- Couplings `J, J₂` are real numbers. Spins are integers `±1`.
- A bond `(i, i+d)` inside the chain is *cut* by a set `F` of sites if exactly one of `i`,
  `i+d` lies in `F`. `C_d` is the number of bonds of range `d` that are cut, and
  `Δn_d = Σ_{cut bonds (i,i+d)} s_i s_{i+d}`. A *run* of `F` is a maximal block of consecutive
  sites of `F`, and a *double* run is one of two sites.
- `p : ℤ`, `q : ℕ`. "`J₂/J = p/q` with `q > 0`, `gcd(|p|, q) = 1`" is written
  `hratio : J₂ / J = p / q`, `hq : 0 < q`, `hpq : Nat.gcd p.natAbs q = 1`, together with
  `hJ : J ≠ 0`.

## Definitions

| Lean | Meaning |
|---|---|
| `IsSpinConfig L s := ∀ i ∈ Icc 1 L, s i = 1 ∨ s i = -1` | `s` is a classical configuration, `s_i = ±1` for `1 ≤ i ≤ L`. |
| `energy J J₂ L s := -J * ∑ i ∈ Icc 1 (L - 1), s i * s (i + 1) - J₂ * ∑ i ∈ Icc 1 (L - 2), s i * s (i + 2)` | `E(s) = ⟨s|H₀|s⟩ = -J Σ_{i=1}^{L-1} s_i s_{i+1} - J₂ Σ_{i=1}^{L-2} s_i s_{i+2}` (spins cast to ℝ). |
| `flipAt F s := fun i => if i ∈ F then -s i else s i` | `s^F`: the spins on `F` reversed. |
| `degree L α := ∑ i ∈ Icc 1 L, α i` | Degree `n = Σ_i α_i` of the process (monomial `t^α`). |
| `touched L α := (Icc 1 L).filter (fun i => 0 < α i)` | Touched set `A = {i : α_i > 0}`. |
| `netFlips L α := (Icc 1 L).filter (fun i => Odd (α i))` | Net flip set `F = {i : α_i odd}`. |
| `IsConnected L α := ∀ i ∈ A, ∀ j ∈ A, i < j → (∀ k ∈ A, ¬ (i < k ∧ k < j)) → j ≤ i + 2` (with `A = touched L α`) | Consecutive touched sites, in increasing order, differ by 1 or 2. |
| `IsLocalLeftEdgeReversal L α := 1 ∈ netFlips L α ∧ ∀ i ∈ netFlips L α, i + 2 ≤ L` | `1 ∈ F`, and `max F ≤ L - 2`: the sites `L-1, L` are not net flips, so the word of `F` ends in at least two zeros. |
| `IsLocalLeftEdgeReversalTouched L α := 1 ∈ netFlips L α ∧ ∀ i ∈ touched L α, i + 2 ≤ L` | The manuscript's wording: two sites to the right of `max A` inside the chain. |
| `K p q := max q ((p.natAbs + q + 1) / 2)` | `K = max{q, ⌈(|p|+q)/2⌉}`; `/` is natural-number division, and `(m+1)/2 = ⌈m/2⌉`. |

Checks on the definitions, proved in Lean:

- `K_eq_ceil : K p q = max q ⌈(|(p : ℝ)| + q) / 2⌉₊`: the definition of `K` agrees with the
  real ceiling.
- `isLocalLeftEdgeReversal_of_touched`: the manuscript's buffer (on `A`) implies the one used
  here (on `F`), so (A1) and (A3) below also hold verbatim for the manuscript's definition.
- `touchedBuffer_of_01`: if every `α_i ∈ {0,1}`, the two buffers are the same, so the (A2)
  witness satisfies the manuscript's definition too.

## Theorems

### (A1) Selection and lower bound — `EdgeSpin.selection_and_lower_bound`

```lean
theorem selection_and_lower_bound
    (J J₂ : ℝ) (hJ : J ≠ 0) (p : ℤ) (q : ℕ) (hq : 0 < q) (hpq : Nat.gcd p.natAbs q = 1)
    (hratio : J₂ / J = p / q)
    (L : ℕ) (s : ℕ → ℤ) (hs : IsSpinConfig L s) (α : ℕ → ℕ)
    (hconn : IsConnected L α) (hloc : IsLocalLeftEdgeReversal L α)
    (heq : energy J J₂ L (flipAt (netFlips L α) s) = energy J J₂ L s) :
    Odd p ∧ K p q ≤ degree L α
```

Line by line: real couplings with `J ≠ 0` and `J₂/J = p/q` in lowest terms, `q > 0`; any chain
length `L`; any classical configuration `s`; any process `α` that is connected and is a local
left-edge reversal; if `E(s^F) = E(s)` then `p` is odd and `n ≥ K`.

Since the multiplicities `α_i` are arbitrary natural numbers, sites that are flipped an even
number of times (temporarily flipped spins) are included, and `F` itself need not be connected;
only `A` is required to be connected.

There is also a core form, `selection_and_lower_bound_of_last_not_flipped`, which reaches the
same conclusion assuming only `1 ∈ F` and `L ∉ F` instead of the two-site buffer.

### (A2) Existence at the bound — `EdgeSpin.existence_at_bound`

```lean
theorem existence_at_bound (J J₂ : ℝ) (hJ : J ≠ 0) (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hratio : J₂ / J = p / q) (hp : Odd p) (L : ℕ) (hL : 2 * K p q + 1 ≤ L) :
    ∃ (s : ℕ → ℤ) (α : ℕ → ℕ), IsSpinConfig L s ∧ (∀ i, α i = 0 ∨ α i = 1) ∧
      IsConnected L α ∧ IsLocalLeftEdgeReversal L α ∧ degree L α = K p q ∧
      (∀ i ∈ netFlips L α, i ≤ 2 * K p q - 1) ∧
      (∀ i ∈ netFlips L α, ∀ j ∈ netFlips L α, ∀ k ∈ netFlips L α,
        i < j → j < k → i + 3 ≤ k) ∧
      energy J J₂ L (flipAt (netFlips L α) s) = energy J J₂ L s
```

For odd `p` and every `L ≥ 2K + 1` there are a classical configuration `s` and a process `α`
with every `α_i ∈ {0, 1}` (each site flipped at most once, so `A = F`), connected, with
`1 ∈ F` and the buffer, of degree exactly `K`, such that `E(s^F) = E(s)`. In addition every
net flip is at most `2K - 1`, and any three net flips `i < j < k` satisfy `k - i ≥ 3` (no three
net flips within three consecutive sites).

Coprimality is not assumed here, which makes the statement stronger.

The witness (`EdgeSpin/Witness.lean`, `EdgeSpin/WitnessChain.lean`) is the manuscript's path:
`h = max{(|p|+1)/2, ⌈q/2⌉}` runs separated by single unflipped sites, `t = ⌊q/2⌋` of them
double, the first run double exactly when `q` is even. Its cut-bond signs are `y₁` on the bond
leaving run 1, `y_j` on both cut bonds of run `j ≥ 2`, `-y_j` on the internal bond of a double
run, and `-y_h` on the bond after the last cut. For this witness, Lean proves
`Δn₁ = 2Σy - y₁ = p`, `Δn₂ = -q` and `|F| = h + t = K`; moreover, the last site of the word is
`2h + t - 1 ≤ 2K - 1`, and runs have length at most 2 (`wf_no_three`).

### (A3) Irrational ratio or `J₂ = 0` — `EdgeSpin.no_degeneracy_irrational_or_zero`

```lean
theorem no_degeneracy_irrational_or_zero
    (J J₂ : ℝ) (hJ : J ≠ 0) (hratio : Irrational (J₂ / J) ∨ J₂ = 0)
    (L : ℕ) (s : ℕ → ℤ) (hs : IsSpinConfig L s) (α : ℕ → ℕ)
    (hloc : IsLocalLeftEdgeReversal L α) :
    energy J J₂ L (flipAt (netFlips L α) s) ≠ energy J J₂ L s
```

For real `J ≠ 0` and `J₂` with `J₂/J` irrational (Mathlib's `Irrational`: not the image of a
rational) or `J₂ = 0`, no local left-edge reversal gives `E(s^F) = E(s)`, and connectivity is
not assumed. Its core form, `no_degeneracy_of_last_not_flipped`, takes any finite set `F` with
`1 ≤ L`, `1 ∈ F`, `L ∉ F`.

### Corollaries

- `EdgeSpin.least_degree`: for `J₂/J = p/q` in lowest terms, `p` odd and `L ≥ 2K + 1`,
  `K` is the least element (`IsLeast`) of the set of degrees `n` of connected local left-edge
  reversals `α` for which some classical `s` has `E(s^F) = E(s)`.
- `EdgeSpin.resonance_iff_odd`: for `J₂/J = p/q` in lowest terms and `L ≥ 2K + 1`, such an
  equal-energy pair exists if and only if `p` is odd.

## Theorem A of the manuscript ("Selection rule and order", label `thm:classical`)

For each part, there is a Lean theorem with the paper's hypotheses.

**(a)** "If `x` is irrational, or `x = p/q` in lowest terms with `q > 0` and `p` even (this
includes `x = 0`), then `E(s^F) ≠ E(s)` for every configuration `s` and every `F` with `1 ∈ F`
and `L ∉ F`."

```lean
theorem no_degeneracy_irrational_or_even (J J₂ : ℝ) (hJ : J ≠ 0)
    (hx : Irrational (J₂ / J) ∨
      ∃ (p : ℤ) (q : ℕ), 0 < q ∧ Nat.gcd p.natAbs q = 1 ∧ J₂ / J = p / q ∧ Even p)
    (L : ℕ) (s : ℕ → ℤ) (hs : IsSpinConfig L s) (F : Finset ℕ) (hF : F ⊆ Icc 1 L)
    (h1 : 1 ∈ F) (hL : L ∉ F) :
    energy J J₂ L (flipAt F s) ≠ energy J J₂ L s
```

Here `F` is any set of sites, with no process, no connectivity and no buffer beyond `L ∉ F`,
and the case `x = 0` corresponds to `p = 0, q = 1`. For rational `x`, the theorem rests on
`parity_selection (…) (F) (hF) (h1 : 1 ∈ F) (hL : L ∉ F) (heq : E(s^F) = E(s)) : Odd p`, which
is proved from the parity of `Δn₁` and `qΔn₁ + pΔn₂ = 0` alone.

**(b)** "Let `x = p/q` in lowest terms with `q > 0` and `p` odd. If `α` has connected support,
`1 ∈ F(α)`, `max supp α ≤ L - 2`, and `E(s^{F(α)}) = E(s)` for some `s`, then `|α| ≥ K`."

```lean
theorem order_bound (J J₂ : ℝ) (hJ : J ≠ 0) (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Nat.gcd p.natAbs q = 1) (hratio : J₂ / J = p / q)
    (L : ℕ) (s : ℕ → ℤ) (hs : IsSpinConfig L s) (α : ℕ → ℕ)
    (hconn : IsConnected L α) (hloc : IsLocalLeftEdgeReversalTouched L α)
    (heq : energy J J₂ L (flipAt (netFlips L α) s) = energy J J₂ L s) :
    Odd p ∧ K p q ≤ degree L α
```

Here `IsLocalLeftEdgeReversalTouched` is the paper's buffer `max supp α ≤ L - 2`. The
hypothesis "`p` odd" is not needed, since the theorem proves it as part of its conclusion.

**(c)** "In case (b), for every `L ≥ 2K+1` there are a configuration `s` and a set
`F = {v₁ < ⋯ < v_K}` with `v₁ = 1` and `v_K ≤ 2K - 1`, such that `E(s^F) = E(s)` and the
subgraph of `Λ` induced on `F` is the path `v₁ - v₂ - ⋯ - v_K`."

```lean
theorem witness_induced_path (J J₂ : ℝ) (hJ : J ≠ 0) (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hratio : J₂ / J = p / q) (hp : Odd p) (L : ℕ) (hL : 2 * K p q + 1 ≤ L) :
    ∃ (s : ℕ → ℤ) (F : Finset ℕ), IsSpinConfig L s ∧ F ⊆ Icc 1 L ∧ 1 ∈ F ∧
      F.card = K p q ∧ (∀ v ∈ F, v ≤ 2 * K p q - 1) ∧
      (∀ i ∈ F, ∀ j ∈ F, i < j → (j ≤ i + 2 ↔ ∀ k ∈ F, ¬ (i < k ∧ k < j))) ∧
      energy J J₂ L (flipAt F s) = energy J J₂ L s
```

Line by line: `F` is a set of `K` sites of the chain (`F.card = K`); `1 ∈ F`, so `v₁ = 1`;
every element is `≤ 2K - 1`, so `v_K ≤ 2K - 1`; and for `i < j` in `F`, `i` and `j` are joined
by a bond of `Λ` (length 1 or 2; `Λ` has both because `p` odd forces `J₂ ≠ 0`) exactly when no
element of `F` lies strictly between them. In other words, the edges of `Λ` inside `F` are
exactly the pairs `{v_j, v_{j+1}}`, i.e. the induced subgraph is the path. This last clause is
proved from connectivity of the witness (consecutive elements differ by 1 or 2) and the window
property `i < j < k ∈ F ⇒ k - i ≥ 3` of `existence_at_bound`. In the paper's notation, the
process `t_{v₁}⋯t_{v_K}` is `α = 1_F`, which is the `α` of `existence_at_bound`.

## Proof route and deviations from the manuscript

While the Lean statements of Theorem A are the manuscript's, some of the proofs take a
different route:

1. Bond-change identity `E(s^F) - E(s) = 2JΔn₁ + 2J₂Δn₂` (`energy_flip_sub`). `Δn_d` is
   defined directly as `Σ_{cut bonds (i,i+d)} s_i s_{i+d}`, which is the manuscript's
   description of `Δn_d`; the broken-bond counts `n_d` themselves are not introduced.
2. Parity. Where the manuscript uses `(-1)^{n₁} = s₁ s_L`, Lean uses `Δn₁ ≡ C₁ (mod 2)` (each
   cut term is `±1`) and `C₁ ≡ [1 ∈ F] + [L ∈ F] (mod 2)` by telescoping, which needs only
   `1 ∈ F`, `L ∉ F`.
3. Reduced ratio. From `qΔn₁ + pΔn₂ = 0`, `Δn₁` odd and `gcd(|p|, q) = 1`: `p` odd,
   `q ≤ |Δn₂|`, `|p| ≤ |Δn₁|` (`ratio_arith`). This is the manuscript's relation `(Δn₁, Δn₂) = m(p, -q)` with `|m| ≥ 1`.
4. `|Δn_d| ≤ C_d` (`abs_bondChange_le`).
5. `n ≥ C₂` and `2n ≥ C₁ + C₂` (`cut_bounds`). In place of the manuscript's run decomposition (in its notation, `C₁ = 2h-1`,
   `C₂ = 2(t+z)+1-u`) and `n ≥ h + t + 2z`, Lean scans the chain from left to right with state
   `(f_{j-1}, f_j, a_{j-1}, a_j)`, where `f, a` are the indicators of `F, A`. Each site costs
   at least 1 if it is in `F` and 2 if it is in `A \ F`. Two integer potentials on the 9
   admissible states satisfy one inequality per step (checked by `decide` over the 64 Boolean
   cases) and one at the start (4 cases), and both potentials are nonnegative. Although
   `decide` is used, this is a finite check that applies to every chain length, not a check of
   particular cases of the theorem. Neither bound needs a right-end buffer.
6. Buffer. Because the cut-count formula needs it, the definition puts the buffer on `F`
   (`max F ≤ L-2`), whereas the manuscript phrases it on `A` (`max A ≤ L-2`), which implies
   ours. The proofs of (A1) and (A3) use only `L ∉ F`.
7. Witness. Lean follows the manuscript's construction with one ordering fixed: after the first
   run come the remaining double runs, then the single runs. Instead of the manuscript's
   subset-sum choice of signs, `y₂, …, y_h` are chosen inductively.
8. Connectivity allows gaps of 1 or 2 for every coupling, as the manuscript does for `JJ₂ ≠ 0`.
   For `J₂ = 0` the manuscript's notion (gaps of 1) is stricter, but nothing is lost: (A3) does
   not use connectivity, and (A1) with `p = 0` gives no equal-energy pair at all.
