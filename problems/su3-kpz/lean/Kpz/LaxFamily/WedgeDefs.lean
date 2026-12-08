import Kpz.LaxFamily.Defs

/-!
# Exterior-power sites: definitions and the statement of thm:wedge

This file imports only `Kpz.LaxFamily.Defs` (itself Mathlib-only). It transcribes the setting of
sec:wedge and the statement of thm:wedge in terms of finite complex
matrices.

## The site `V = ∧^a ℂ^d`

The fermionic Fock space `∧ℂ^d` has the orthonormal basis `e_I`, `I ⊆ {0, …, d-1}`
(`Finset (Fin d)`), and the annihilation operators `c_p` (`fockC`) with the Jordan–Wigner sign:
`c_p e_I = (-1)^{#{i ∈ I : i < p}} e_{I∖{p}}` if `p ∈ I` and `c_p e_I = 0` otherwise. The operator
`c_p^* c_q` maps `e_I` to `± e_{(I∖{q})∪{p}}` if `q ∈ I`, `p ∉ I ∖ {q}` (and to `0` otherwise), with
the sign of the reordering `e_{i_1} ∧ ⋯ ∧ e_{i_a}`; on the `a`-particle space `∧^a ℂ^d` it is the
action `e^∧_pq` of the matrix unit `E_pq ∈ 𝔤𝔩(d)` (sec:wedge). The site is `ℂ^n` with
`n = C(d, a)`, identified with `∧^a ℂ^d` by any bijection `w : Fin n ≃ {I // |I| = a}` (`e_{w i}`
is the `i`-th basis vector); `wedgeE w p q` is the matrix of `e^∧_pq`, and
`wedgeOf w M = Σ_pq M_pq e^∧_pq` is the induced action of `M ∈ 𝔤𝔩(d)`.

## The bond `h^{(a)}`

With `X_VV = Σ_pq e^∧_pq ⊗ e^∧_qp` on `V ⊗ V` (`wedgeXX`), `m_a = min(a, d-a)` and the values
`θ_j = a - j(j+1)` (`0 ≤ j ≤ m_a`), the bond is `h^{(a)} = -2 Σ_j H_j P_j` (eq:wedge-bond)
with `H_j = Σ_{i=1}^j 1/i` (`harmonic j`) and
`P_j = Π_{i ≠ j} (X_VV - θ_i)/(θ_j - θ_i)` (the Lagrange basis polynomial at the nodes `θ_i`
evaluated at `X_VV`). This is the formula of lem:wedge-basic(iii) for the projection of
`V ⊗ V` onto the summand `V_{μ_j}` of eq:wedge-square; here it serves as the definition, and the
proofs use only that `Π_j (X_VV - θ_j) = 0` (so that the `P_j` are the spectral projections of
`X_VV`).

## The group

As in `PermLaxFamily`, `SU(d)` enters through an orthonormal basis `t^b` of the traceless
Hermitian `d × d` matrices for `(x, y) = 2 Tr(xy)` (`IsDefiningRep`, the normalization of Part I),
whose structure constants are those of `S.𝔤`; the site representation is `D^b = π_V(t^b)`
(`S.V.T b = wedgeOf w (t^b)`).
-/

noncomputable section

open Matrix Finset
open scoped Kronecker

namespace Kpz.LaxFamily

/-- The annihilation operator `c_p` on the fermionic Fock space `∧ℂ^d` (basis `e_I`,
`I ⊆ Fin d`): `c_p e_J = (-1)^{#{i ∈ J : i < p}} e_{J∖{p}}` for `p ∈ J`, and `0` otherwise. -/
def fockC (d : ℕ) (p : Fin d) : Matrix (Finset (Fin d)) (Finset (Fin d)) ℂ :=
  Matrix.of fun I J => if p ∈ J ∧ I = J.erase p then (-1) ^ (J.filter (· < p)).card else 0

/-- The index set `{I ⊆ Fin d : |I| = a}` of the basis `e_I` of `∧^a ℂ^d`. -/
abbrev WIdx (d a : ℕ) := {I : Finset (Fin d) // I.card = a}

variable {n d a : ℕ}

/-- The matrix of `e^∧_pq` on `V = ∧^a ℂ^d` in the basis `e_{w i}`: the restriction of
`c_p^* c_q` to the `a`-particle space. -/
def wedgeE (w : Fin n ≃ WIdx d a) (p q : Fin d) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => ((fockC d p)ᴴ * fockC d q) (w i).1 (w j).1

/-- The action `Σ_pq M_pq e^∧_pq` of `M ∈ 𝔤𝔩(d)` on `∧^a ℂ^d`. -/
def wedgeOf (w : Fin n ≃ WIdx d a) (M : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ p, ∑ q, M p q • wedgeE w p q

/-- `X_VV = Σ_pq e^∧_pq ⊗ e^∧_qp` on `V ⊗ V` (lem:wedge-basic(iii)). -/
def wedgeXX (w : Fin n ≃ WIdx d a) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  ∑ p, ∑ q, wedgeE w p q ⊗ₖ wedgeE w q p

/-- `m_a = min(a, d - a)`. -/
def wedgeM (d a : ℕ) : ℕ := min a (d - a)

/-- The eigenvalues `θ_j = a - j(j+1)` of `X_VV` (lem:wedge-basic(iii)). -/
def wedgeNodes (a : ℕ) (j : ℕ) : ℂ := (a : ℂ) - (j : ℂ) * ((j : ℂ) + 1)

/-- The bond `h^{(a)} = -2 Σ_{j=0}^{m_a} H_j P_j` of eq:wedge-bond, with `P_j` the
Lagrange basis polynomial `Π_{i ≠ j} (X - θ_i)/(θ_j - θ_i)` evaluated at `X_VV`
(lem:wedge-basic(iii)). -/
def wedgeBond (w : Fin n ≃ WIdx d a) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  ∑ j ∈ range (wedgeM d a + 1), (-2 * ((harmonic j : ℚ) : ℂ)) •
    Polynomial.aeval (wedgeXX w) (Lagrange.basis (range (wedgeM d a + 1)) (wedgeNodes a) j)

/-- The `D^b = π(t^b)` of the representation `D` on `ℂ^d` are an orthonormal basis of the
traceless Hermitian `d × d` matrices for `(x, y) = 2 Tr(xy)`: `D` is the defining representation
of `SU(d)` with the normalization of Part I (`Tr(t^a t^b) = ½ δ_ab`, sec:lax). -/
def IsDefiningRep {N d : ℕ} {𝔤 : LieAlg N} (D : Rep 𝔤 (Fin d)) : Prop :=
  (∀ b, trace (D.T b) = 0) ∧
  (∀ b c, trace (D.T b * D.T c) = if b = c then (1 / 2 : ℂ) else 0) ∧
  ∀ M : Matrix (Fin d) (Fin d) ℂ, Mᴴ = M → trace M = 0 → M ∈ Submodule.span ℝ (Set.range D.T)

/-- **Exterior-power sites** (thm:wedge). Let `d ≥ 2`, `1 ≤ a ≤ d - 1`, let `D` be the
defining representation of `SU(d)` (with the structure constants of `S.𝔤`), and let the site of
`S` be `V = ∧^a ℂ^d` (`D^b = π_V(t^b)`) with the bond `h^{(a)}` of eq:wedge-bond, for a bijection
`w` between `Fin n` and the basis `e_I`, `|I| = a`. For a nonzero real charge `q = π_V(y)`, the
auxiliary spaces
`Aux_s = Sym^s ℂ^d` (`dim = C(s+d-1, d-1)`) with `Z_s = X^{𝔤𝔩} - (s-a)/2` (lem:wedge-basic) form
a two-eigenvalue Lax family with `κ_X = 2`, `c_s = sa/d - (s-a)/2`, `W_s = (s+a)²/4`,
`κ = κ_a = a(d-a)/(d-1)` and `γ_s = s(s+d)/((d+1)κ_a)` (so `σ = 1/2`, `Γ = 1/((d+1)κ_a)`). -/
def WedgeLaxFamily : Prop :=
  ∀ (d a N n : ℕ) (S : Setting N n) (D : Rep S.𝔤 (Fin d)) (w : Fin n ≃ WIdx d a),
    1 ≤ a → a + 1 ≤ d → IsDefiningRep D →
    (∀ b, S.V.T b = wedgeOf w (D.T b)) → S.h = wedgeBond w →
    ∀ y : Fin N → ℝ, y ≠ 0 →
    ∃ (ι : ℕ → Type) (_ : ∀ s, Fintype (ι s)) (_ : ∀ s, DecidableEq (ι s)) (F : LaxData S ι),
      IsLaxFamily y F ∧
      (∀ s, Fintype.card (ι s) = (s + d - 1).choose (d - 1)) ∧
      F.κX = 2 ∧ (∀ s, F.c s = (s : ℝ) * a / d - ((s : ℝ) - a) / 2) ∧
      (∀ s, F.W s = ((s : ℝ) + a) ^ 2 / 4) ∧
      F.κ = (a : ℝ) * ((d : ℝ) - a) / ((d : ℝ) - 1) ∧
      ∀ s, F.γ s = (s : ℝ) * ((s : ℝ) + d) / (((d : ℝ) + 1) * ((a : ℝ) * ((d : ℝ) - a) / ((d : ℝ) - 1)))

end Kpz.LaxFamily
