import Kpz.Defs

/-!
# Constants of Part I for a two-eigenvalue Lax family

thm:lax-family runs the argument of Part I for a general
two-eigenvalue Lax family (def:lax-family). The proof lists the places where the
`SU(d)`-specific numbers of Part I change. This file collects them as the fields of one structure
`LConsts`, so that the abstract core of Part I can be proved once for all of them.

* `ι = ‖j_0‖²/χ` replaces `I_k(ℝ) = 2` (lem:lf-current).
* `ρ = (1+|c_adj|)/2 < 1` replaces `ρ_d` (proof of thm:lax-family, from (R4)).
* `p_s` with `0 ≤ p_s ≤ 1`, `p_s ≤ C_fr/s²` (R7) gives `α_n = 1-(1-p_s)^n ≤ C_fr n/s²`
  (proof of thm:lax-family), replacing `p_s = γ_s/W_0²` and the constant `16`.
* `C_W` replaces `√2` in the frequency window `‖E_v(k)(x_k - T_s(k)x_k)‖ ≤ C_W s² v`, which
  is required only for `s ≥ s₀` (proof of thm:lax-family).
* `A` bounds the numerical coefficients of the one-row bound (`4ρ^n + 8α_n` in Part I,
  eq:one-row-datum) and of cor:mixed (`2√2ρ^n` and `2√(2R₀)α_n` in Part I, `2√(ιR₀)α_n`
  for a Lax family, proof of thm:lax-family).
* `C_⋆, C_blk, ε₀, C_loc, s₀` are the constants of prop:block, cor:mixed,
  prop:localize-products and eq:one-row-datum, as in `Kpz.Consts`.
* `κ = ½κ_X²c_V C_adj`, `W_s`, `γ_s` enter the overlap of the rapidity rows (lem:charge-row(iii),
  proof of thm:lax-family: `g = 2uκγ_sχ/W²`, `λ = 1-κ/W`, `W = u² + W_s`), and `σ, Γ` with (R8)
  (`W_s = σ²s² + O(s)`, `γ_s = Γs² + O(s)`) give the floor constant
  `b = (2/3)^{3/2} Γ√κ/σ²` of eq:lf-floor.
* `W_s > 0` (R1) and `κ ≤ 2W_s` whenever `γ_s ≠ 0`; the latter makes `|λ| < 1` for `u ≠ 0`, which
  the geometric series of the floor overlap needs. It is a consequence of (R1)
  (`Kpz.LaxChain.kappa_le_two_W`).

For the permutation chain `ι = 2`, `ρ = ρ_d`, `p_s = γ_s/W_0²`, `C_fr = 16`, `C_W = √2`,
`κ = 1`, `W_s = (s+1)²/4`, `γ_s = s(s+d)/(d+1)`, `σ = 1/2`, `Γ = 1/(d+1)`
(`Kpz.LaxChain.toL`).
-/

noncomputable section

open Real

namespace Kpz.LaxChain

/-- The constants of Part I for a two-eigenvalue Lax family (see the module docstring). -/
structure LConsts where
  /-- `ι = ‖j_0‖²/χ`. -/
  ι : ℝ
  ι_pos : 0 < ι
  /-- `ρ = (1+|c_adj|)/2`. -/
  ρ : ℝ
  ρ_pos : 0 < ρ
  ρ_lt_one : ρ < 1
  /-- Coefficient of the one-row and mixed-overlap bounds. -/
  A : ℝ
  A_pos : 0 < A
  /-- Window constant. -/
  CW : ℝ
  CW_pos : 0 < CW
  /-- `p_s` of (R7). -/
  p : ℕ → ℝ
  Cfr : ℝ
  p_nonneg : ∀ s, 0 ≤ p s
  p_le_one : ∀ s, 1 ≤ s → p s ≤ 1
  p_le : ∀ s, 1 ≤ s → p s ≤ Cfr / (s : ℝ) ^ 2
  Cstar : ℝ
  Cblk : ℝ
  eps0 : ℝ
  Cloc : ℝ
  s0 : ℕ
  Cstar_pos : 0 < Cstar
  Cblk_nonneg : 0 ≤ Cblk
  eps0_pos : 0 < eps0
  Cloc_pos : 0 < Cloc
  one_le_s0 : 1 ≤ s0
  /-- `κ = ½ κ_X² c_V C_adj`. -/
  κ : ℝ
  κ_pos : 0 < κ
  /-- `W_s` of (R1). -/
  W : ℕ → ℝ
  /-- `γ_s = τ_{Aux_s}(π_s(y)²)/χ` of (R8). -/
  γ : ℕ → ℝ
  /-- `W_s > 0` (R1). -/
  W_pos : ∀ s, 1 ≤ s → 0 < W s
  /-- `κ ≤ 2W_s` whenever `γ_s ≠ 0`, i.e. `|λ| ≤ 1` for `λ = 1 - κ/W_s`; for a Lax family this
  follows from (R1) (`Kpz.LaxChain.kappa_le_two_W`). -/
  W_half : ∀ s, 1 ≤ s → γ s ≠ 0 → κ ≤ 2 * W s
  γ_nonneg : ∀ s, 0 ≤ γ s
  /-- The growth constants of (R8). -/
  σ : ℝ
  Γ : ℝ
  C8 : ℝ
  σ_pos : 0 < σ
  Γ_pos : 0 < Γ
  growth : ∀ s : ℕ, 1 ≤ s → |W s - σ ^ 2 * (s : ℝ) ^ 2| ≤ C8 * s ∧
    |γ s - Γ * (s : ℝ) ^ 2| ≤ C8 * s

namespace LConsts

variable (c : LConsts)

/-- `α_n = 1-(1-p_s)^n` (proof of thm:lax-family). -/
def alpha (s n : ℕ) : ℝ := 1 - (1 - c.p s) ^ n

/-- `λ = C_⋆ (J+1)^{3/2} √r / s` with `r = R₀+1` (prop:block). -/
def lam (R₀ s J : ℕ) : ℝ :=
  c.Cstar * ((J : ℝ) + 1) ^ ((3 : ℝ) / 2) * Real.sqrt ((R₀ : ℝ) + 1) / s

/-- `W = u² + W_s`. -/
def Wu (s : ℕ) (u : ℝ) : ℝ := u ^ 2 + c.W s

/-- `⟨j_0, b_n⟩/χ` for the row `T_{s,u}` of a Lax family (lem:charge-row(iii) with the proof of thm:lax-family):
`(2uκγ_s/W²) λ^{n-1}` for `n ≥ 1` and `0` for `n ≤ 0`, with `W = u² + W_s`, `λ = 1-κ/W`. -/
def ovj (s : ℕ) (u : ℝ) (n : ℤ) : ℂ :=
  if 1 ≤ n then ((2 * u * c.κ * c.γ s / (c.Wu s u) ^ 2 * (1 - c.κ / c.Wu s u) ^ (n - 1).toNat
    : ℝ) : ℂ)
  else 0

/-- The floor constant `b = (2/3)^{3/2} Γ√κ/σ²` of eq:lf-floor. -/
def bL : ℝ := (2 / 3 : ℝ) ^ ((3 : ℝ) / 2) * c.Γ * Real.sqrt c.κ / c.σ ^ 2

/-- Every factor `F_{s,N}` of a product of Fejér averages has `s ≥ s₀` and `N ≥ 1`. -/
def LValid (G : List (ℕ × ℕ)) : Prop := ∀ p ∈ G, c.s0 ≤ p.1 ∧ 1 ≤ p.2

/-! ### Elementary estimates -/

variable {c}

lemma LValid.valid {G : List (ℕ × ℕ)} (hG : c.LValid G) : Valid G := fun p hp =>
  ⟨c.one_le_s0.trans (hG p hp).1, (hG p hp).2⟩

lemma LValid.tail {p : ℕ × ℕ} {G : List (ℕ × ℕ)} (hG : c.LValid (p :: G)) : c.LValid G :=
  fun q hq => hG q (List.mem_cons_of_mem p hq)

lemma LValid.cons {p : ℕ × ℕ} {G : List (ℕ × ℕ)} (hp : c.s0 ≤ p.1) (hN : 1 ≤ p.2)
    (hG : c.LValid G) : c.LValid (p :: G) := by
  intro q hq
  rcases List.mem_cons.mp hq with h | h
  · subst h; exact ⟨hp, hN⟩
  · exact hG q h

variable (c)

lemma ρ_nonneg : 0 ≤ c.ρ := c.ρ_pos.le

lemma Cfr_nonneg : 0 ≤ c.Cfr := by
  have h := c.p_le 1 le_rfl
  have := c.p_nonneg 1
  norm_num at h
  linarith

lemma alpha_nonneg (s n : ℕ) (hs : 1 ≤ s) : 0 ≤ c.alpha s n := by
  unfold alpha
  have h0 : 0 ≤ 1 - c.p s := by linarith [c.p_le_one s hs]
  have h1 : 1 - c.p s ≤ 1 := by linarith [c.p_nonneg s]
  have : (1 - c.p s) ^ n ≤ 1 := pow_le_one₀ h0 h1
  linarith

lemma alpha_le (s n : ℕ) (hs : 1 ≤ s) : c.alpha s n ≤ c.Cfr * n / (s : ℝ) ^ 2 := by
  have hb : 1 + (n : ℝ) * (-c.p s) ≤ (1 + -c.p s) ^ n :=
    one_add_mul_le_pow (by linarith [c.p_le_one s hs]) n
  have hp := c.p_le s hs
  have h3 : (n : ℝ) * c.p s ≤ n * (c.Cfr / (s : ℝ) ^ 2) := by gcongr
  have e : 1 + -c.p s = 1 - c.p s := by ring
  rw [e] at hb
  have e2 : c.Cfr * (n : ℝ) / (s : ℝ) ^ 2 = n * (c.Cfr / (s : ℝ) ^ 2) := by ring
  unfold alpha
  rw [e2]
  linarith

lemma lam_nonneg (R₀ s J : ℕ) : 0 ≤ c.lam R₀ s J := by
  unfold LConsts.lam
  have := c.Cstar_pos
  positivity

lemma bL_pos : 0 < c.bL := by
  unfold bL
  have := c.Γ_pos; have := c.κ_pos; have := c.σ_pos
  have : 0 < Real.sqrt c.κ := Real.sqrt_pos.mpr c.κ_pos
  positivity

lemma Wu_pos (s : ℕ) (hs : 1 ≤ s) (u : ℝ) : 0 < c.Wu s u := by
  unfold Wu; have := c.W_pos s hs; positivity

end LConsts

end Kpz.LaxChain
