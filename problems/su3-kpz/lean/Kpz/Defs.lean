import Mathlib

/-!
# Basic definitions

Explicit quantities of the manuscript `../manuscript/su3-kpz.tex` (cited by the labels of its
statements and equations), as functions of `d`, `s`, `u`, `n`, `k`:

* `cd d = (d-3)/(d+1)` and `rho d = (1+|c_d|)/2` (lem:adjoint-scalar);
* `ps d s = γ_s/W_0^2 = 16 s (s+d)/((d+1)(s+1)^4)` and `alpha d s n = 1-(1-p_s)^n`
  (introduction of sec:current);
* `Dk k = |1-e^{ik}| = 2|sin(k/2)|` (def:SI);
* `Phi L = √(L log(2+L))` (conventions, sec:intro);
* `bd d = 8√(2/3)/(3(d+1))` (thm:floor);
* `gam d s = γ_s = s(s+d)/(d+1)`, `Wu s u = u^2+(s+1)^2/4` (thm:floor);
* `ovj d s u n = ⟨j_0, b_n⟩/χ` for the row `T_{s,u}` (lem:charge-row(iii)):
  `g λ^{n-1}/χ` for `n ≥ 1` and `0` for `n ≤ 0`, with `g = 2uχγ_s/W^2`, `λ = 1-1/W`;
* products of Fejér averages: a list `[(s_p,N_p), …, (s_1,N_1)]` encodes
  `G = F_{s_p,N_p} ⋯ F_{s_1,N_1}` (prop:localize-products, eq:telescope-G), `cost G = B(G) = Σ N_i s_i^2`;
* `lam c R₀ s J = C_⋆ (J+1)^{3/2} √r / s` with `r = R₀+1` (prop:block).
-/

noncomputable section

open Real

namespace Kpz

/-- Constants that the manuscript introduces as "depending only on `d`" and that enter the
interface: `C_⋆` and `ε₀` of prop:block; `Cblk`, the constant `C` of cor:mixed,
which is twice the `C` of prop:block because cor:mixed applies prop:block to the
two bonds `{-1,0}` and `{0,1}` (proof of cor:mixed); the constant `C_d` of
prop:localize-products; and the threshold `s₀(d)` of eq:one-row-datum. Theorems are stated
in the form `∀ c : Consts, ∃ C, ∀ chain with constants c, …`, so the constants they produce
depend only on these numbers (hence only on `d`). -/
structure Consts where
  d : ℕ
  two_le_d : 2 ≤ d
  Cstar : ℝ
  Cblk : ℝ
  eps0 : ℝ
  Cloc : ℝ
  s0 : ℕ
  Cstar_pos : 0 < Cstar
  Cblk_nonneg : 0 ≤ Cblk
  eps0_pos : 0 < eps0
  Cloc_pos : 0 < Cloc

/-- `c_d = (d-3)/(d+1)` (lem:adjoint-scalar). -/
def cd (d : ℕ) : ℝ := ((d : ℝ) - 3) / ((d : ℝ) + 1)

/-- `ρ_d = (1+|c_d|)/2 < 1` (lem:adjoint-scalar). -/
def rho (d : ℕ) : ℝ := (1 + |cd d|) / 2

/-- `p_s = γ_s/W_0^2 = 16 s(s+d)/((d+1)(s+1)^4)` (introduction of sec:current). -/
def ps (d s : ℕ) : ℝ := 16 * (s : ℝ) * ((s : ℝ) + d) / (((d : ℝ) + 1) * ((s : ℝ) + 1) ^ 4)

/-- `α_n = 1-(1-p_s)^n` (introduction of sec:current). -/
def alpha (d s n : ℕ) : ℝ := 1 - (1 - ps d s) ^ n

/-- `D_k = |1-e^{ik}| = 2|sin(k/2)|` (def:SI). -/
def Dk (k : ℝ) : ℝ := 2 * |Real.sin (k / 2)|

/-- `Φ(L) = √(L log(2+L))` (conventions, sec:intro). -/
def Phi (L : ℝ) : ℝ := Real.sqrt (L * Real.log (2 + L))

/-- `b_d = 8√(2/3)/(3(d+1))` (thm:floor). -/
def bd (d : ℕ) : ℝ := 8 * Real.sqrt (2 / 3) / (3 * ((d : ℝ) + 1))

/-- `γ_s = s(s+d)/(d+1)` (thm:floor). -/
def gam (d s : ℕ) : ℝ := (s : ℝ) * ((s : ℝ) + d) / ((d : ℝ) + 1)

/-- `W = u^2+(s+1)^2/4` (thm:floor). -/
def Wu (s : ℕ) (u : ℝ) : ℝ := u ^ 2 + ((s : ℝ) + 1) ^ 2 / 4

/-- `⟨j_0, b_n⟩/χ` for the row `T_{s,u}` (lem:charge-row(iii)):
`(2uγ_s/W^2) λ^{n-1}` for `n ≥ 1`, `0` for `n ≤ 0`, `λ = 1-1/W`. -/
def ovj (d s : ℕ) (u : ℝ) (n : ℤ) : ℂ :=
  if 1 ≤ n then ((2 * u * gam d s / (Wu s u) ^ 2 * (1 - 1 / Wu s u) ^ (n - 1).toNat : ℝ) : ℂ)
  else 0

/-- `B(G) = Σ_i N_i s_i^2` for `G` encoded as a list of pairs `(s_i, N_i)` (prop:localize-products). -/
def cost (G : List (ℕ × ℕ)) : ℕ := (G.map fun p => p.2 * p.1 ^ 2).sum

/-- Every factor `F_{s,N}` of `G` has `s ≥ 1` and `N ≥ 1`. -/
def Valid (G : List (ℕ × ℕ)) : Prop := ∀ p ∈ G, 1 ≤ p.1 ∧ 1 ≤ p.2

/-- `λ = C_⋆ (J+1)^{3/2} √r / s` with `r = R₀+1` (prop:block). -/
def lam (c : Consts) (R₀ s J : ℕ) : ℝ :=
  c.Cstar * ((J : ℝ) + 1) ^ ((3 : ℝ) / 2) * Real.sqrt ((R₀ : ℝ) + 1) / s

section Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The Fejér average `F_{s,N} = N^{-1} Σ_{n<N} T_s^n` of an operator `T`. -/
def fejer (T : H →L[ℂ] H) (N : ℕ) : H →L[ℂ] H :=
  ((N : ℂ)⁻¹) • ∑ n ∈ Finset.range N, T ^ n

/-- The product `G = F_{s_p,N_p} ⋯ F_{s_1,N_1}`; the head of the list is the outermost factor. -/
def prodOp (T : ℕ → H →L[ℂ] H) : List (ℕ × ℕ) → H →L[ℂ] H
  | [] => 1
  | p :: G => fejer (T p.1) p.2 * prodOp T G

end Operators

end Kpz
