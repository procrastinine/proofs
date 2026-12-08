import Mathlib

/-!
# Two-eigenvalue Lax families: definitions and statements (Part III, sec:groups-axioms)

This file imports only Mathlib. It transcribes the setting of sec:groups-axioms,
def:lax-family and the statements proved in `Kpz/LaxFamily/` in terms of finite
complex matrices.

## Finite-matrix form of the setting

The manuscript fixes a compact connected simple group `G`, an orthonormal basis `t^1, …, t^N` of
the Hermitian elements `i𝔤` for an `Ad`-invariant inner product, and irreducible unitary
representations. Here the group enters only through its represented Lie algebra:

* `LieAlg N` records the structure constants `f_{bce}` of the basis `t^b`
  (`[t^b, t^c] = i Σ_e f_{bce} t^e`), which are real and totally antisymmetric because the basis
  is orthonormal for an invariant form, the adjoint Casimir `C_adj`
  (`Σ_b [t^b,[t^b,y]] = C_adj y`) and simplicity (no nonzero proper `ad`-invariant subspace).
* `Rep 𝔤 ι` is a representation on `ℂ^ι` by Hermitian matrices `T^b = π(t^b)` with the same
  structure constants, irreducible in the form "the commutant is `ℂ·1`" (equivalent to
  irreducibility for unitary representations by Schur's lemma and complete reducibility, and the
  commutant of `π(G)` equals that of `π(𝔤)` for connected `G`), together with the constant `c`
  of `τ(T^b T^c) = c δ_bc` (which exists by invariance, irreducibility and simplicity).
* Invariance of the bond under `π_V(g) ⊗ π_V(g)` is stated infinitesimally,
  `[h, D^b ⊗ 1 + 1 ⊗ D^b] = 0`, which is equivalent for connected `G`.
* In (R4) the group element `g_0` enters as `π_V(g_0) = exp(i Σ_b θ_b D^b)`: every element of a
  compact connected Lie group is the exponential of an element of its Lie algebra. The normalized
  adjoint character is `χ_adj(g_0)/N = Σ_b τ_V(D^b U D^b U^*)/(N c_V)` with `U = π_V(g_0)`,
  because `(x, y) = τ_V(π_V(x) π_V(y))/c_V` on `i𝔤` and `π_V(Ad_{g_0} x) = U π_V(x) U^*`.
* In (R6) "there are orthonormal bases in which `Z_s` is real" is used in the equivalent form
  "there is a symmetric unitary `V` with `V Z̄ V^* = Z`" for the auxiliary factor (if
  `w Z w^*` is real for a unitary `w`, take `V = w^* w̄`); the torus is described by elements
  `H_k ∈ i𝔤` acting diagonally on `V` with pairwise distinct joint eigenvalues.
* In (R5) the expected hitting times of `0` are bounded through a nonnegative supersolution of
  the first-step equations; the expected hitting times are the minimal nonnegative supersolution,
  so this is equivalent to the bound on the hitting times.
* In (R4) the coherent-state bound is required without spectator factors; the version with a
  spectator space `𝒮` follows by tensoring the operator inequality with `id_𝒮`.

Every manuscript Lax family gives a Lax family in the sense of `IsLaxFamily` (the hypotheses here
are implied by the manuscript's), so statements proved for all `IsLaxFamily` hold for all
manuscript Lax families.

## Statements

* `LfOnesite`: lem:lf-onesite from (R1), with (iii) from (R1)–(R2).
* `LfCurrent`: lem:lf-current, the two-site facts behind it.
* `PermLaxFamily`: the `SU(d)` permutation chain (the permutation-chain example after def:lax-family) is a two-eigenvalue Lax family with
  the constants listed there.
-/

noncomputable section

open Matrix Finset
open scoped Kronecker

namespace Kpz.LaxFamily

/-! ### Traces, partial traces and tensor embeddings -/

section Tensor

variable {ι κ κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype κ'] [DecidableEq κ']

/-- The normalized trace `τ(M) = Tr(M)/dim`. -/
def ntr (M : Matrix ι ι ℂ) : ℂ := (Fintype.card ι : ℂ)⁻¹ * trace M

/-- The normalized partial trace over the second tensor factor of `ℂ^ι ⊗ ℂ^κ`
(`τ_site` when the second factor is a site). -/
def trR (M : Matrix (ι × κ) (ι × κ) ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun a a' => (Fintype.card κ : ℂ)⁻¹ * ∑ x, M (a, x) (a', x)

/-- The normalized partial trace over the first tensor factor of `ℂ^ι ⊗ ℂ^κ`. -/
def trL (M : Matrix (ι × κ) (ι × κ) ℂ) : Matrix κ κ ℂ :=
  Matrix.of fun x x' => (Fintype.card ι : ℂ)⁻¹ * ∑ a, M (a, x) (a, x')

/-- On `ℂ^ι ⊗ ℂ^κ ⊗ ℂ^κ'`, the normalized partial trace over the middle factor. -/
def trMid (M : Matrix (ι × κ × κ') (ι × κ × κ') ℂ) : Matrix (ι × κ') (ι × κ') ℂ :=
  Matrix.of fun i i' => (Fintype.card κ : ℂ)⁻¹ * ∑ x, M (i.1, x, i.2) (i'.1, x, i'.2)

/-- An operator on factors 1, 2 of `ℂ^ι ⊗ ℂ^κ ⊗ ℂ^κ'` (identity on factor 3). -/
def emb12 (Z : Matrix (ι × κ) (ι × κ) ℂ) : Matrix (ι × κ × κ') (ι × κ × κ') ℂ :=
  Matrix.of fun i i' => Z (i.1, i.2.1) (i'.1, i'.2.1) * if i.2.2 = i'.2.2 then 1 else 0

/-- An operator on factors 1, 3 of `ℂ^ι ⊗ ℂ^κ ⊗ ℂ^κ'` (identity on factor 2). -/
def emb13 (Z : Matrix (ι × κ') (ι × κ') ℂ) : Matrix (ι × κ × κ') (ι × κ × κ') ℂ :=
  Matrix.of fun i i' => Z (i.1, i.2.2) (i'.1, i'.2.2) * if i.2.1 = i'.2.1 then 1 else 0

/-- An operator on factors 2, 3 of `ℂ^ι ⊗ ℂ^κ ⊗ ℂ^κ'` (identity on factor 1). -/
def emb23 (h : Matrix (κ × κ') (κ × κ') ℂ) : Matrix (ι × κ × κ') (ι × κ × κ') ℂ :=
  Matrix.of fun i i' => (if i.1 = i'.1 then 1 else 0) * h i.2 i'.2

/-- The swap `P` of `ℂ^κ ⊗ ℂ^κ`. -/
def swapM : Matrix (κ × κ) (κ × κ) ℂ :=
  Matrix.of fun i i' => if i.1 = i'.2 ∧ i.2 = i'.1 then 1 else 0

/-- The vector `ξ ⊗ ψ`. -/
def kvec (ξ : ι → ℂ) (ψ : κ → ℂ) : ι × κ → ℂ := fun i => ξ i.1 * ψ i.2

/-- The squared Euclidean norm of a vector. -/
def nsq (v : ι → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

/-- The commutator map `Y ↦ [T, Y]` on `End(ℂ^ι)`. -/
def adM (T : Matrix ι ι ℂ) : Module.End ℂ (Matrix ι ι ℂ) :=
  LinearMap.mulLeft ℂ T - LinearMap.mulRight ℂ T

/-- `φ ⊗ id` on `End(ℂ^ι ⊗ ℂ^κ) = End(ℂ^ι) ⊗ End(ℂ^κ)`, for `φ` acting on `End(ℂ^ι)`. -/
def liftL (φ : Module.End ℂ (Matrix ι ι ℂ)) (Z : Matrix (ι × κ) (ι × κ) ℂ) :
    Matrix (ι × κ) (ι × κ) ℂ :=
  Matrix.of fun i i' => φ (Matrix.of fun a a' => Z (a, i.2) (a', i'.2)) i.1 i'.1

end Tensor

/-! ### The represented Lie algebra and its representations -/

/-- Structure constants of an orthonormal basis `t^1, …, t^N` of `i𝔤` for an `Ad`-invariant
inner product, for a compact simple `𝔤` (setting of sec:groups-axioms):
`[t^b, t^c] = i Σ_e f b c e t^e`. -/
structure LieAlg (N : ℕ) where
  /-- The structure constants. -/
  f : Fin N → Fin N → Fin N → ℝ
  /-- Antisymmetry in the first two indices. -/
  f_anti : ∀ b c e, f c b e = -f b c e
  /-- Cyclic symmetry (with `f_anti`: total antisymmetry, from invariance of the inner product). -/
  f_cyc : ∀ b c e, f c e b = f b c e
  /-- The adjoint Casimir `C_adj`. -/
  Cadj : ℝ
  Cadj_pos : 0 < Cadj
  /-- `Σ_b [t^b, [t^b, t^c]] = C_adj t^c`. -/
  casimir : ∀ c g, ∑ b, ∑ e, f b c e * f b g e = if c = g then Cadj else 0
  /-- Simplicity: an `ad`-invariant subspace of `i𝔤 ≅ ℝ^N` is `0` or everything
  (`ad_b v = Σ_c v_c f_{bc·}` is the coordinate form of `y ↦ -i[t^b, y]`). -/
  simple : ∀ S : Submodule ℝ (Fin N → ℝ),
    (∀ b, ∀ v ∈ S, (fun e => ∑ c, f b c e * v c) ∈ S) → S = ⊥ ∨ S = ⊤

/-- An irreducible unitary representation of `𝔤` on `ℂ^ι`: `T b = π(t^b)`. -/
structure Rep {N : ℕ} (𝔤 : LieAlg N) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- The represented basis elements. -/
  T : Fin N → Matrix ι ι ℂ
  herm : ∀ b, (T b)ᴴ = T b
  comm : ∀ b c, T b * T c - T c * T b = Complex.I • ∑ e, (𝔤.f b c e : ℂ) • T e
  /-- Irreducibility: the commutant is `ℂ·1`. -/
  irred : ∀ M : Matrix ι ι ℂ, (∀ b, M * T b = T b * M) → ∃ z : ℂ, M = z • 1
  /-- The constant `c` with `τ(T^b T^c) = c δ_bc`. -/
  cT : ℝ
  trace_orth : ∀ b c, ntr (T b * T c) = if b = c then (cT : ℂ) else 0

namespace Rep

variable {N : ℕ} {𝔤 : LieAlg N} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `π(y) = Σ_b y_b T^b` for `y = Σ_b y_b t^b ∈ i𝔤`. -/
def act (A : Rep 𝔤 ι) (y : Fin N → ℝ) : Matrix ι ι ℂ := ∑ b, (y b : ℂ) • A.T b

/-- The Casimir of the conjugation action, `𝒞 M = Σ_b [T^b, [T^b, M]]`. -/
def cas (A : Rep 𝔤 ι) (M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ b, (A.T b * (A.T b * M - M * A.T b) - (A.T b * M - M * A.T b) * A.T b)

end Rep

/-- The setting of sec:groups-axioms: a site `V = ℂ^n`, `n ≥ 2`, carrying an
irreducible representation `D^b = V.T b`, and a bond `h` on `V ⊗ V` that is Hermitian,
invariant, swap-symmetric and not a multiple of the identity. -/
structure Setting (N n : ℕ) where
  𝔤 : LieAlg N
  V : Rep 𝔤 (Fin n)
  two_le : 2 ≤ n
  h : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ
  h_herm : hᴴ = h
  h_inv : ∀ b, h * (V.T b ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) + (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ V.T b)
    = (V.T b ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) + (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ V.T b) * h
  h_swap : swapM * h * swapM = h
  h_ne : ∀ z : ℂ, h ≠ z • 1

/-! ### Lax data and the properties (R1)–(R8) -/

section Lax

variable {N n : ℕ} (S : Setting N n)

/-- The data of def:lax-family: auxiliary representations `Aux_s = ℂ^{ι s}`, the
constants `κ_X` and `c_s`, and the constants `W_s` of (R1). -/
structure LaxData (ι : ℕ → Type*) [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] where
  aux : ∀ s, Rep S.𝔤 (ι s)
  κX : ℝ
  c : ℕ → ℝ
  W : ℕ → ℝ

variable {S} {ι : ℕ → Type*} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)]

namespace LaxData

variable (F : LaxData S ι)

/-- `X_s = Σ_b T^b ⊗ D^b` on `Aux_s ⊗ V`. -/
def X (s : ℕ) : Matrix (ι s × Fin n) (ι s × Fin n) ℂ :=
  ∑ b, (F.aux s).T b ⊗ₖ S.V.T b

/-- `Z_s = κ_X X_s + c_s`. -/
def Z (s : ℕ) : Matrix (ι s × Fin n) (ι s × Fin n) ℂ :=
  (F.κX : ℂ) • F.X s + (F.c s : ℂ) • 1

/-- `L_s(u) = u + i Z_s`. -/
def L (s : ℕ) (u : ℝ) : Matrix (ι s × Fin n) (ι s × Fin n) ℂ :=
  (u : ℂ) • 1 + Complex.I • F.Z s

/-- The Lax operator `R_s(u) = (u + i Z_s)/√(u² + W_s)`. -/
def R (s : ℕ) (u : ℝ) : Matrix (ι s × Fin n) (ι s × Fin n) ℂ :=
  ((Real.sqrt (u ^ 2 + F.W s))⁻¹ : ℂ) • F.L s u

/-- `γ_s = τ_A(π_s(y)²)/χ = c_{Aux_s}/c_V` (R8). -/
def γ (s : ℕ) : ℝ := (F.aux s).cT / S.V.cT

/-- `κ = ½ κ_X² c_V C_adj`. -/
def κ : ℝ := F.κX ^ 2 * S.V.cT * S.𝔤.Cadj / 2

/-- (R1) Two eigenvalues. -/
def R1 : Prop := ∀ s, 1 ≤ s → 0 < F.W s ∧ F.Z s * F.Z s = (F.W s : ℂ) • 1

/-- (R2) Sutherland relation on `Aux_s ⊗ V_1 ⊗ V_2`: `i[h_12, L_2 L_1] = L_1 - L_2`. -/
def R2 : Prop := ∀ s, 1 ≤ s → ∀ u : ℝ,
  Complex.I • (emb23 S.h * (emb13 (F.L s u) * emb12 (F.L s u))
      - (emb13 (F.L s u) * emb12 (F.L s u)) * emb23 S.h)
    = emb12 (F.L s u) - emb13 (F.L s u)

/-- (R3) Interchange: a unitary `𝖱` on `Aux_s ⊗ Aux_t` with `𝖱 Z_s Z_t 𝖱^* = Z_t Z_s` on
`Aux_s ⊗ Aux_t ⊗ V`. -/
def R3 : Prop := ∀ s t, 1 ≤ s → 1 ≤ t →
  ∃ U : Matrix (ι s × ι t) (ι s × ι t) ℂ, U * Uᴴ = 1 ∧
    emb12 U * (emb13 (F.Z s) * emb23 (F.Z t)) * emb12 Uᴴ = emb23 (F.Z t) * emb13 (F.Z s)

/-- (R4) Coherent limit, with `π_V(g_0) = exp(i Σ_b θ_b D^b)`. -/
def R4 : Prop := ∃ θ : Fin N → ℝ, ∃ Ccoh : ℝ, ∃ ξ : ∀ s, ι s → ℂ, ∃ ω : ℕ → ℂ,
  (∀ s, 1 ≤ s → nsq (ξ s) = 1 ∧ ‖ω s‖ = 1 ∧
    ∀ ψ : Fin n → ℂ,
      nsq (F.R s 0 *ᵥ kvec (ξ s) ψ
          - ω s • kvec (ξ s) (NormedSpace.exp (Complex.I • S.V.act θ) *ᵥ ψ))
        ≤ Ccoh ^ 2 / s * nsq ψ) ∧
  ‖∑ b, ntr (S.V.T b * NormedSpace.exp (Complex.I • S.V.act θ) * S.V.T b
      * (NormedSpace.exp (Complex.I • S.V.act θ))ᴴ)‖ < N * S.V.cT

/-- The sector decomposition of `End(Aux)` under conjugation required in (R5): orthogonal
projections `P j`, `j ∈ J = Fin (k+1)`, onto pairwise inequivalent irreducible subspaces, with
`P 0` the projection onto `ℂ·1`. -/
structure Sectors {α : Type*} [Fintype α] [DecidableEq α] (T : Fin N → Matrix α α ℂ) where
  k : ℕ
  P : Fin (k + 1) → Module.End ℂ (Matrix α α ℂ)
  idem : ∀ j, P j ∘ₗ P j = P j
  orth : ∀ j l, j ≠ l → P j ∘ₗ P l = 0
  sum : ∑ j, P j = LinearMap.id
  selfadj : ∀ j X Y, trace ((P j X)ᴴ * Y) = trace (Xᴴ * P j Y)
  equivariant : ∀ j b, P j ∘ₗ adM (T b) = adM (T b) ∘ₗ P j
  range_zero : LinearMap.range (P 0) = Submodule.span ℂ {1}
  nonzero : ∀ j, P j ≠ 0
  irred : ∀ j (M : Submodule ℂ (Matrix α α ℂ)), M ≤ LinearMap.range (P j) →
    (∀ b, ∀ Y ∈ M, adM (T b) Y ∈ M) → M = ⊥ ∨ M = LinearMap.range (P j)
  inequiv : ∀ j l, j ≠ l → ∀ φ : Module.End ℂ (Matrix α α ℂ),
    (∀ b, φ ∘ₗ adM (T b) = adM (T b) ∘ₗ φ) → P l ∘ₗ φ ∘ₗ P j = 0

/-- The degree filtration required in (R5), with the Casimir bound `𝒞 ≤ C_deg (D+1)²` on
`𝒟_D`. -/
structure Filtration {α : Type*} [Fintype α] [DecidableEq α] (A : Rep S.𝔤 α) (Cdeg : ℝ) where
  D : ℕ → Submodule ℂ (Matrix α α ℂ)
  zero : D 0 = Submodule.span ℂ {1}
  mono : Monotone D
  exhaust : ∃ D₀, D D₀ = ⊤
  inv : ∀ m b, ∀ Y ∈ D m, adM (A.T b) Y ∈ D m
  mulL : ∀ m b, ∀ Y ∈ D m, A.T b * Y ∈ D (m + 1)
  mulR : ∀ m b, ∀ Y ∈ D m, Y * A.T b ∈ D (m + 1)
  cas : ∀ m, ∀ Y ∈ D m,
    (trace (Yᴴ * A.cas Y)).re ≤ Cdeg * ((m : ℝ) + 1) ^ 2 * (trace (Yᴴ * Y)).re

/-- eq:pjl: the sector chain of a gate `R` on `Aux ⊗ ℂ^κ`,
`p_jl = h_j^{-1} Σ_β ‖Π_l 𝒱_β Π_j‖²_HS` with `𝒱(Y) = R^*(Y ⊗ 1)R = Σ_β 𝒱_β(Y) ⊗ f_β` for
orthonormal site letters `f_β`; equivalently `h_j^{-1} |κ|^{-1} Σ_{a,a'} ‖(Π_l ⊗ id)𝒱(Π_j e_{aa'})‖²`
with the unnormalized Hilbert–Schmidt norm. -/
def pjl {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]
    (R : Matrix (α × κ) (α × κ) ℂ) (Pj Pl : Module.End ℂ (Matrix α α ℂ)) : ℝ :=
  ((Module.finrank ℂ (LinearMap.range Pj) : ℝ))⁻¹ * (Fintype.card κ : ℝ)⁻¹ *
    ∑ a, ∑ a', (trace ((liftL Pl (Rᴴ * (Pj (Matrix.single a a' 1) ⊗ₖ 1) * R))ᴴ
      * liftL Pl (Rᴴ * (Pj (Matrix.single a a' 1) ⊗ₖ 1) * R))).re

/-- (R5) Sectors and absorption. -/
def R5 : Prop := ∃ Cdeg Cabs : ℝ, ∀ s, 1 ≤ s →
  ∃ Sec : Sectors (F.aux s).T, ∃ _ : Filtration (F.aux s) Cdeg,
  ∃ m : Fin (Sec.k + 1) → ℝ, m 0 = 0 ∧ (∀ j, 0 ≤ m j) ∧
    (∀ j, j ≠ 0 → 1 + ∑ l, pjl (F.R s 0) (Sec.P j) (Sec.P l) * m l ≤ m j) ∧
    ∀ j, m j ≤ Cabs * ((s : ℝ) + 1) ^ 2 * Real.log (2 + s)

/-- (R6) Reality, for the charge `q = π_V(y)`. -/
def R6 (y : Fin N → ℝ) : Prop :=
  ∃ u : Matrix (Fin n) (Fin n) ℂ, u * uᴴ = 1 ∧ ∃ r : ℕ, ∃ H : Fin r → Fin N → ℝ,
    (∀ i i', (((u ⊗ₖ u) * S.h * (u ⊗ₖ u)ᴴ) i i').im = 0) ∧
    (∀ k x x', x ≠ x' → (u * S.V.act (H k) * uᴴ) x x' = 0) ∧
    (∀ x x', (∀ k, (u * S.V.act (H k) * uᴴ) x x = (u * S.V.act (H k) * uᴴ) x' x') → x = x') ∧
    y ∈ Submodule.span ℝ (Set.range H) ∧
    ∀ s, 1 ≤ s → ∃ Vs : Matrix (ι s) (ι s) ℂ, Vs * Vsᴴ = 1 ∧ Vsᵀ = Vs ∧
      (Vs ⊗ₖ (uᴴ * u.map star)) * (F.Z s).map star * (Vs ⊗ₖ (uᴴ * u.map star))ᴴ = F.Z s

/-- (R7) Fresh registers: `Y ↦ τ_site(R_s(0)^*(1 ⊗ Y)R_s(0))` has squared norm `≤ C_fr s^{-2}` on
traceless `Y` (normalized Hilbert–Schmidt norms). -/
def R7 : Prop := ∃ Cfr : ℝ, ∀ s, 1 ≤ s → ∀ Y : Matrix (Fin n) (Fin n) ℂ, trace Y = 0 →
  (ntr ((trR ((F.R s 0)ᴴ * (1 ⊗ₖ Y) * F.R s 0))ᴴ * trR ((F.R s 0)ᴴ * (1 ⊗ₖ Y) * F.R s 0))).re
    ≤ Cfr / (s : ℝ) ^ 2 * (ntr (Yᴴ * Y)).re

/-- (R8) Growth: `W_s = σ²s² + O(s)` and `γ_s = Γ s² + O(s)`. -/
def R8 : Prop := ∃ σ Γ C : ℝ, 0 < σ ∧ 0 < Γ ∧ ∀ s, 1 ≤ s →
  |F.W s - σ ^ 2 * (s : ℝ) ^ 2| ≤ C * s ∧ |F.γ s - Γ * (s : ℝ) ^ 2| ≤ C * s

end LaxData

/-- def:lax-family: `F` is a two-eigenvalue Lax family for `(G, V, h)` and the
charge `q = π_V(y)`. -/
structure IsLaxFamily (y : Fin N → ℝ) (F : LaxData S ι) : Prop where
  κX_pos : 0 < F.κX
  r1 : F.R1
  r2 : F.R2
  r3 : F.R3
  r4 : F.R4
  r5 : F.R5
  r6 : F.R6 y
  r7 : F.R7
  r8 : F.R8

end Lax

/-! ### Statements -/

/-- The operator `Z = κ_X Σ_b T^b ⊗ D^b + c` on `Aux ⊗ V` for one auxiliary representation. -/
def Zof {N n : ℕ} {S : Setting N n} {α : Type*} [Fintype α] [DecidableEq α] (A : Rep S.𝔤 α)
    (κX c : ℝ) : Matrix (α × Fin n) (α × Fin n) ℂ :=
  (κX : ℂ) • ∑ b, A.T b ⊗ₖ S.V.T b + (c : ℂ) • 1

/-- The Lax operator `R(u) = (u + iZ)/√(u² + W)`. -/
def Rof {N n : ℕ} {S : Setting N n} {α : Type*} [Fintype α] [DecidableEq α] (A : Rep S.𝔤 α)
    (κX c W u : ℝ) : Matrix (α × Fin n) (α × Fin n) ℂ :=
  ((Real.sqrt (u ^ 2 + W))⁻¹ : ℂ) • ((u : ℂ) • 1 + Complex.I • Zof A κX c)

/-- **lem:lf-onesite**, items (i), (ii), (iv), from (R1) for one auxiliary space
`Aux = ℂ^α` (`Z² = W_s`, `W_s > 0`); `Q = π_s(y)`, `q = π_V(y)`, `λ = 1 - κ/W`,
`W = u² + W_s`, `κ = ½ κ_X² c_V C_adj`.
(i) `τ_site(R(0)^*(M ⊗ 1)R(0)) = M - κ_X² c_V/(2W_s) 𝒞M`, and for every `u`,
`τ_site(R^*(Q ⊗ 1)R) = τ_site(R(Q ⊗ 1)R^*) = λ Q`;
(ii) `τ_site(R^*(1 ⊗ q)R) = τ_site(R(1 ⊗ q)R^*) = (κ/W) Q`;
(iv) `R` commutes with `T^b ⊗ 1 + 1 ⊗ D^b` (infinitesimal form of the invariance under
`π_s(g) ⊗ π_V(g)`), and `Z` commutes with `Q ⊗ 1 + 1 ⊗ q`. -/
def LfOnesite : Prop :=
  ∀ (N n : ℕ) (S : Setting N n) (α : Type) [Fintype α] [DecidableEq α] (A : Rep S.𝔤 α)
    (κX c Ws : ℝ), 0 < Ws → Zof A κX c * Zof A κX c = (Ws : ℂ) • 1 →
  (∀ M : Matrix α α ℂ,
      trR ((Rof A κX c Ws 0)ᴴ * (M ⊗ₖ 1) * Rof A κX c Ws 0)
        = M - ((κX ^ 2 * S.V.cT / (2 * Ws) : ℝ) : ℂ) • A.cas M) ∧
  (∀ (y : Fin N → ℝ) (u : ℝ),
      trR ((Rof A κX c Ws u)ᴴ * (A.act y ⊗ₖ 1) * Rof A κX c Ws u)
        = ((1 - κX ^ 2 * S.V.cT * S.𝔤.Cadj / 2 / (u ^ 2 + Ws) : ℝ) : ℂ) • A.act y ∧
      trR (Rof A κX c Ws u * (A.act y ⊗ₖ 1) * (Rof A κX c Ws u)ᴴ)
        = ((1 - κX ^ 2 * S.V.cT * S.𝔤.Cadj / 2 / (u ^ 2 + Ws) : ℝ) : ℂ) • A.act y) ∧
  (∀ (y : Fin N → ℝ) (u : ℝ),
      trR ((Rof A κX c Ws u)ᴴ * (1 ⊗ₖ S.V.act y) * Rof A κX c Ws u)
        = ((κX ^ 2 * S.V.cT * S.𝔤.Cadj / 2 / (u ^ 2 + Ws) : ℝ) : ℂ) • A.act y ∧
      trR (Rof A κX c Ws u * (1 ⊗ₖ S.V.act y) * (Rof A κX c Ws u)ᴴ)
        = ((κX ^ 2 * S.V.cT * S.𝔤.Cadj / 2 / (u ^ 2 + Ws) : ℝ) : ℂ) • A.act y) ∧
  (∀ (b : Fin N) (u : ℝ),
      Rof A κX c Ws u * (A.T b ⊗ₖ 1 + 1 ⊗ₖ S.V.T b) = (A.T b ⊗ₖ 1 + 1 ⊗ₖ S.V.T b) * Rof A κX c Ws u) ∧
  (∀ y : Fin N → ℝ,
      Zof A κX c * (A.act y ⊗ₖ 1 + 1 ⊗ₖ S.V.act y) = (A.act y ⊗ₖ 1 + 1 ⊗ₖ S.V.act y) * Zof A κX c)

/-- **lem:lf-onesite (iii)**, from (R1) and (R2): on `Aux ⊗ V_0 ⊗ V_1`,
`τ_0(R_0 h_01 R_0^*) = e_h + Z_1/W` for a real constant `e_h`. -/
def LfOnesiteIII : Prop :=
  ∀ (N n : ℕ) (S : Setting N n) (α : Type) [Fintype α] [DecidableEq α] (A : Rep S.𝔤 α)
    (κX c Ws : ℝ), 0 < Ws → Zof A κX c * Zof A κX c = (Ws : ℂ) • 1 →
  ∀ u : ℝ,
    Complex.I • (emb23 S.h * (emb13 ((u : ℂ) • 1 + Complex.I • Zof A κX c)
        * emb12 ((u : ℂ) • 1 + Complex.I • Zof A κX c))
      - (emb13 ((u : ℂ) • 1 + Complex.I • Zof A κX c)
        * emb12 ((u : ℂ) • 1 + Complex.I • Zof A κX c)) * emb23 S.h)
      = emb12 ((u : ℂ) • 1 + Complex.I • Zof A κX c)
        - emb13 ((u : ℂ) • 1 + Complex.I • Zof A κX c) →
    ∃ eh : ℝ, trMid (emb12 (Rof A κX c Ws u) * emb23 S.h * emb12 (Rof A κX c Ws u)ᴴ)
      = (eh : ℂ) • 1 + ((u ^ 2 + Ws : ℝ)⁻¹ : ℂ) • Zof A κX c

/-- **lem:lf-current**, two-site form. For the charge `q = π_V(y)`, `y ≠ 0`, and the
current density `j = i[h, 1 ⊗ q]` on `V ⊗ V`: `h` commutes with `q ⊗ 1 + 1 ⊗ q` (continuity
equation and charge conservation), `j` is Hermitian, both normalized partial traces of `j`
vanish (no one-site part; `⟨q_x, j_y⟩ = 0`), and `ι = τ(j²)/χ` satisfies `0 < ι < ∞`, where
`χ = τ(q²) > 0`. -/
def LfCurrent : Prop :=
  ∀ (N n : ℕ) (S : Setting N n) (y : Fin N → ℝ), y ≠ 0 →
    S.h * (S.V.act y ⊗ₖ 1 + 1 ⊗ₖ S.V.act y) = (S.V.act y ⊗ₖ 1 + 1 ⊗ₖ S.V.act y) * S.h ∧
    (Complex.I • (S.h * (1 ⊗ₖ S.V.act y) - (1 ⊗ₖ S.V.act y) * S.h))ᴴ
      = Complex.I • (S.h * (1 ⊗ₖ S.V.act y) - (1 ⊗ₖ S.V.act y) * S.h) ∧
    trL (Complex.I • (S.h * (1 ⊗ₖ S.V.act y) - (1 ⊗ₖ S.V.act y) * S.h)) = 0 ∧
    trR (Complex.I • (S.h * (1 ⊗ₖ S.V.act y) - (1 ⊗ₖ S.V.act y) * S.h)) = 0 ∧
    0 < (ntr (S.V.act y * S.V.act y)).re ∧
    0 < (ntr (Complex.I • (S.h * (1 ⊗ₖ S.V.act y) - (1 ⊗ₖ S.V.act y) * S.h)
      * (Complex.I • (S.h * (1 ⊗ₖ S.V.act y) - (1 ⊗ₖ S.V.act y) * S.h)))).re

/-- The `D^b` form an orthonormal basis of the traceless Hermitian `d × d` matrices for
`(x, y) = 2 Tr(xy)`: the defining representation of `SU(d)` with the normalization of Part I
(`Tr(t^a t^b) = ½ δ_ab`, sec:lax). -/
def IsDefiningSU {N d : ℕ} (S : Setting N d) : Prop :=
  (∀ b, trace (S.V.T b) = 0) ∧
  (∀ b c, trace (S.V.T b * S.V.T c) = if b = c then (1 / 2 : ℂ) else 0) ∧
  ∀ M : Matrix (Fin d) (Fin d) ℂ, Mᴴ = M → trace M = 0 → M ∈ Submodule.span ℝ (Set.range S.V.T)

/-- **The permutation chain is a two-eigenvalue Lax family** (the permutation-chain example after def:lax-family). For `d ≥ 2`, the
defining representation of `SU(d)` on `ℂ^d` with the swap bond `h = P` and a nonzero real
charge `q = π_V(y)` admits a two-eigenvalue Lax family with
`dim Aux_s = C(s+d-1, d-1)` (`Aux_s = Sym^s ℂ^d`), `κ_X = 2`, `c_s = s/d - (s-1)/2`,
`W_s = (s+1)²/4`, `κ = 1`, `γ_s = s(s+d)/(d+1)`. -/
def PermLaxFamily : Prop :=
  ∀ (d N : ℕ) (S : Setting N d), IsDefiningSU S → S.h = swapM →
    ∀ y : Fin N → ℝ, y ≠ 0 →
    ∃ (ι : ℕ → Type) (_ : ∀ s, Fintype (ι s)) (_ : ∀ s, DecidableEq (ι s)) (F : LaxData S ι),
      IsLaxFamily y F ∧
      (∀ s, Fintype.card (ι s) = (s + d - 1).choose (d - 1)) ∧
      F.κX = 2 ∧ (∀ s, F.c s = (s : ℝ) / d - ((s : ℝ) - 1) / 2) ∧
      (∀ s, F.W s = ((s : ℝ) + 1) ^ 2 / 4) ∧ F.κ = 1 ∧
      ∀ s, F.γ s = (s : ℝ) * ((s : ℝ) + d) / ((d : ℝ) + 1)

end Kpz.LaxFamily
