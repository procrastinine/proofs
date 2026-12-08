import Kpz.LaxChain.Defs
import Kpz.Estimates

/-!
# The interface of the abstract argument: fibres and chains as structures with fields

Two layers.

* A fibre: the data at one wavevector `k` that is *good*, i.e. lies outside the countable union
  of null sets on which the countably many almost-everywhere statements of the manuscript fail.
  The fibre Hilbert space `𝒦` is the type parameter `H`. Every field is a statement the
  manuscript proves for almost every `k` (each for a countable family of parameters), or a
  consequence of one.
* A chain: the everywhere-defined measures `S_k`, `I_k` (lem:measures-everywhere, def:SI), the
  statements the manuscript proves for *every* `k`, the a.e. set of good `k` with a fibre at
  each, and the real-space data `c_t(x)` used in sec:spreading.

Each layer comes in two forms.

* `LFibre c H k I S` and `LChain c H`, with constants `c : LConsts`: the form of thm:lax-family,
  in which the numbers that the proof of thm:lax-family changes are constants: `I_k(ℝ) = ι`,
  the window bound `C_W s² v` for `s ≥ s₀`, the one-row bound `A ρ^n + A α_n`, the coefficients
  `A ρ^n`, `A √R₀ α_n` of the mixed-overlap bound, and the rapidity-row overlap
  `⟨j_0, b_n⟩/χ = (2uκγ_s/W²)(1-κ/W)^{n-1}` for nonzero rational rapidity. Every abstract
  theorem is proved for this form.
* `Fibre c H k I S` and `Chain c H`, with constants `c : Consts`: the permutation chain of
  Part I, with `I_k(ℝ) = 2` and the row estimates of Part I. `Kpz.Fibre.exists_concrete_chain`
  constructs one for every nonzero traceless Hermitian charge.

`toL c` gives the constants of `LConsts` for the permutation chain (`ι = 2`, `ρ = ρ_d`, `A = 8`,
`C_W = √2`, `p_s = γ_s/W_0²`, `C_fr = 16`, `κ = 1`, `W_s = (s+1)²/4`, `γ_s = s(s+d)/(d+1)`,
`σ = 1/2`, `Γ = 1/(d+1)`), and `Kpz.Fibre.toL`, `Kpz.Chain.toL` turn a fibre and a chain of
Part I into an `LFibre` and an `LChain` with these constants. The theorems about `Kpz.Chain` are
obtained from those about `LChain` through this map. `bL_toL`: the floor constant
`b = (2/3)^{3/2}Γ√κ/σ²` of eq:lf-floor is `b_d = 8√(2/3)/(3(d+1))` of eq:floor.
-/

noncomputable section

open Real MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace Kpz

/-- Data at one good wavevector `k`. `I` and `S` are the measures `I_k`, `S_k`. -/
structure Fibre (c : Consts) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (k : ℝ) (I S : Measure ℝ) where
  /-- `x_k = 𝗑[k]`, the current fibre (def:SI). -/
  x : H
  /-- `e_k = e[k]`, the charge fibre (def:SI). -/
  e : H
  /-- `P B = 1_B(K(k))`, the spectral projections of the fibre Liouvillian `K(k)`. -/
  P : Set ℝ → (H →L[ℂ] H)
  /-- `T s = T_s(k)`, fibre of the zero-rapidity row with auxiliary `Sym^s ℂ^d`. -/
  T : ℕ → (H →L[ℂ] H)
  /-- `Tu s q = T_{s,q}(k)`, fibre of the row at rational rapidity `q`. -/
  Tu : ℕ → ℚ → (H →L[ℂ] H)
  -- spectral resolution of the self-adjoint fibre `K(k)` (sec:fibers)
  P_adj : ∀ B, MeasurableSet B → ContinuousLinearMap.adjoint (P B) = P B
  P_univ : P univ = 1
  P_inter : ∀ A B, MeasurableSet A → MeasurableSet B → P (A ∩ B) = P A * P B
  P_union : ∀ A B, MeasurableSet A → MeasurableSet B → Disjoint A B → P (A ∪ B) = P A + P B
  /-- `I_k` is the spectral measure of `K(k)` in `x_k` (lem:measures-everywhere). -/
  I_eq : ∀ B, MeasurableSet B → I B = ENNReal.ofReal (‖P B x‖ ^ 2)
  /-- `S_k` is the spectral measure of `K(k)` in `e_k` (lem:measures-everywhere). -/
  S_eq : ∀ B, MeasurableSet B → S B = ENNReal.ofReal (‖P B e‖ ^ 2)
  -- zero-rapidity rows (prop:rows-commute, cor:row-unitary)
  T_norm : ∀ s, 1 ≤ s → ‖T s‖ ≤ 1
  T_comm : ∀ s t, 1 ≤ s → 1 ≤ t → T s * T t = T t * T s
  TP_comm : ∀ s B, 1 ≤ s → MeasurableSet B → T s * P B = P B * T s
  /-- prop:window, with `E_v(k) = P [-v,v]`. -/
  window : ∀ (s : ℕ) (v : ℝ), 1 ≤ s → 0 < v →
    ‖P (Icc (-v) v) (x - T s x)‖ ≤ Real.sqrt 2 * (s : ℝ) ^ 2 * v
  /-- eq:one-row-datum (stated at proved in prop:one-row). -/
  one_row : ∀ s n : ℕ, c.s0 ≤ s → 1 ≤ s → 1 ≤ n →
    ‖⟪x, (T s ^ n) x⟫_ℂ‖ ≤ 4 * rho c.d ^ n + 8 * alpha c.d s n
  /-- prop:localize-products combined with cor:mixed through
  rem:uniform-null: the localized vector `O[k]` near `(G^*G𝗑)[k] = G(k)^*G(k)x_k`
  obeys the mixed-overlap bound. -/
  localize_mixed : ∀ (G : List (ℕ × ℕ)) (β Υ : ℕ), Valid G → 1 ≤ β → 3 ≤ Υ →
    cost G ≤ Υ → (∀ p ∈ G, p.1 ≤ Υ) →
    ∃ R₀ : ℕ, 2 ≤ R₀ ∧
      (R₀ : ℝ) ≤ max 2 (c.Cloc * β * (Real.log Υ) ^ 2 * (1 + (cost G : ℝ))) ∧
      ∃ o : H,
        ‖ContinuousLinearMap.adjoint (prodOp T G) (prodOp T G x) - o‖ ≤ ((Υ : ℝ) ^ β)⁻¹ ∧
        ∀ s J n : ℕ, 1 ≤ s → 2 ≤ J → lam c R₀ s J ≤ c.eps0 →
          ((J : ℝ) + 1) / Real.sqrt ((s : ℝ) + 1) ≤ c.eps0 → 1 ≤ n →
          ‖⟪o, (T s ^ n) x⟫_ℂ‖ ≤ ‖o‖ * (2 * Real.sqrt 2 * rho c.d ^ n
            + c.Cblk * Real.sqrt ((R₀ : ℝ) + 1) * lam c R₀ s J ^ ((J : ℝ) / 2)
            + 2 * Real.sqrt (2 * R₀) * alpha c.d s n)
  -- rows at rational rapidity (lem:row-K, lem:row-basic(ii))
  Tu_norm : ∀ s q, 1 ≤ s → ‖Tu s q‖ ≤ 1
  TuP_comm : ∀ s q B, 1 ≤ s → MeasurableSet B → Tu s q * P B = P B * Tu s q
  /-- Proof of thm:floor: eq:fiber-anchored with lem:charge-row(i),(iii) and
  `⟨j_0,q_m⟩ = 0`: `⟨x_k, T_{s,u}(k) e_k⟩ = Σ_m z^m ⟨𝗑, T_{s,u} 𝖲^m e⟩`, `z = e^{-ik}`. -/
  overlap : ∀ (s : ℕ) (q : ℚ), 1 ≤ s →
    ⟪x, Tu s q e⟫_ℂ = ∑' m : ℤ, Complex.exp (-(k : ℂ) * Complex.I) ^ m *
      (ovj c.d s (q : ℝ) (m - 1) - ovj c.d s (q : ℝ) m)

/-- `m_1 = ∫ |ω| dS_k` (sec:floor). -/
def m1 (S : Measure ℝ) : ℝ := ∫ ω, |ω| ∂S

/-- The chain: everywhere-defined measures, a.e.-good fibres, real-space correlations. -/
structure Chain (c : Consts) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- `I_k`, the current spectral measure (def:SI), for every `k`. -/
  I : ℝ → Measure ℝ
  /-- `S_k`, the charge structure factor (def:SI), for every `k`. -/
  S : ℝ → Measure ℝ
  /-- The good wavevectors. -/
  good : Set ℝ
  ae_good : ∀ᵐ k, k ∈ good
  fib : ∀ k ∈ good, Fibre c H k (I k) (S k)
  /-- lem:ward: `S_k(ℝ) = 1`. -/
  S_prob : ∀ k, IsProbabilityMeasure (S k)
  /-- lem:ward: `I_k(ℝ) = 2`. -/
  I_univ : ∀ k, I k univ = 2
  /-- eq:ward: `ω^2 dS_k = D_k^2 dI_k` for every `k`. -/
  ward : ∀ k, (S k).withDensity (fun ω => ENNReal.ofReal (ω ^ 2))
    = ENNReal.ofReal (Dk k ^ 2) • I k
  /-- lem:measures-everywhere, last sentence, for `B = 𝗑`. -/
  extend : ∀ (U : Set ℝ) (g : ℝ≥0∞), IsOpen U → (∀ᵐ k, I k U ≤ g) → ∀ k, I k U ≤ g
  /-- Proof of thm:floor: `m_1` is continuous in `k`. -/
  m1_cont : Continuous fun k => m1 (S k)
  /-- `c_t(x) = τ(q_x τ_t(q_0))/χ` (lem:symmetries). -/
  ct : ℝ → ℤ → ℝ
  /-- lem:symmetries, consequence of the exponential decay in `x` (for each fixed
  `t`): `Σ_x (1 + x²)|c_t(x)| < ∞`. -/
  ct_summable : ∀ t, Summable fun x : ℤ => (1 + (x : ℝ) ^ 2) * |ct t x|
  /-- lem:symmetries: `Σ_x c_t(x) = 1`. -/
  ct_sum : ∀ t, ∑' x : ℤ, ct t x = 1
  /-- lem:ward, real part: `∫ cos(ωt) dS_k = Σ_x cos(kx) c_t(x)`. -/
  fourier : ∀ k t, ∫ ω, Real.cos (ω * t) ∂(S k) = ∑' x : ℤ, Real.cos (k * x) * ct t x

end Kpz

namespace Kpz.LaxChain

/-- Data at one good wavevector `k` (as `Kpz.Fibre`, with the constants of `LConsts`). -/
structure LFibre (c : LConsts) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (k : ℝ) (I S : Measure ℝ) where
  /-- `x_k = 𝗑[k]`, the current fibre (def:SI). -/
  x : H
  /-- `e_k = e[k]`, the charge fibre (def:SI). -/
  e : H
  /-- `P B = 1_B(K(k))`, the spectral projections of the fibre Liouvillian `K(k)`. -/
  P : Set ℝ → (H →L[ℂ] H)
  /-- `T s = T_s(k)`, fibre of the zero-rapidity row with auxiliary space `Aux_s`. -/
  T : ℕ → (H →L[ℂ] H)
  /-- `Tu s q = T_{s,q}(k)`, fibre of the row at rational rapidity `q`. -/
  Tu : ℕ → ℚ → (H →L[ℂ] H)
  P_adj : ∀ B, MeasurableSet B → ContinuousLinearMap.adjoint (P B) = P B
  P_univ : P univ = 1
  P_inter : ∀ A B, MeasurableSet A → MeasurableSet B → P (A ∩ B) = P A * P B
  P_union : ∀ A B, MeasurableSet A → MeasurableSet B → Disjoint A B → P (A ∪ B) = P A + P B
  /-- `I_k` is the spectral measure of `K(k)` in `x_k`. -/
  I_eq : ∀ B, MeasurableSet B → I B = ENNReal.ofReal (‖P B x‖ ^ 2)
  /-- `S_k` is the spectral measure of `K(k)` in `e_k`. -/
  S_eq : ∀ B, MeasurableSet B → S B = ENNReal.ofReal (‖P B e‖ ^ 2)
  T_norm : ∀ s, 1 ≤ s → ‖T s‖ ≤ 1
  T_comm : ∀ s t, 1 ≤ s → 1 ≤ t → T s * T t = T t * T s
  TP_comm : ∀ s B, 1 ≤ s → MeasurableSet B → T s * P B = P B * T s
  /-- prop:window for a Lax family (proof of thm:lax-family), for `s ≥ s₀`. -/
  window : ∀ (s : ℕ) (v : ℝ), c.s0 ≤ s → 0 < v →
    ‖P (Icc (-v) v) (x - T s x)‖ ≤ c.CW * (s : ℝ) ^ 2 * v
  /-- eq:one-row-datum (prop:one-row) for a Lax family (proof of thm:lax-family). -/
  one_row : ∀ s n : ℕ, c.s0 ≤ s → 1 ≤ n →
    ‖⟪x, (T s ^ n) x⟫_ℂ‖ ≤ c.A * c.ρ ^ n + c.A * c.alpha s n
  /-- prop:localize-products with cor:mixed for a Lax family
  (proof of thm:lax-family). -/
  localize_mixed : ∀ (G : List (ℕ × ℕ)) (β Υ : ℕ), c.LValid G → 1 ≤ β → 3 ≤ Υ →
    cost G ≤ Υ → (∀ p ∈ G, p.1 ≤ Υ) →
    ∃ R₀ : ℕ, 2 ≤ R₀ ∧
      (R₀ : ℝ) ≤ max 2 (c.Cloc * β * (Real.log Υ) ^ 2 * (1 + (cost G : ℝ))) ∧
      ∃ o : H,
        ‖ContinuousLinearMap.adjoint (prodOp T G) (prodOp T G x) - o‖ ≤ ((Υ : ℝ) ^ β)⁻¹ ∧
        ∀ s J n : ℕ, c.s0 ≤ s → 2 ≤ J → c.lam R₀ s J ≤ c.eps0 →
          ((J : ℝ) + 1) / Real.sqrt ((s : ℝ) + 1) ≤ c.eps0 → 1 ≤ n →
          ‖⟪o, (T s ^ n) x⟫_ℂ‖ ≤ ‖o‖ * (c.A * c.ρ ^ n
            + c.Cblk * Real.sqrt ((R₀ : ℝ) + 1) * c.lam R₀ s J ^ ((J : ℝ) / 2)
            + c.A * Real.sqrt R₀ * c.alpha s n)
  Tu_norm : ∀ s q, 1 ≤ s → ‖Tu s q‖ ≤ 1
  TuP_comm : ∀ s q B, 1 ≤ s → MeasurableSet B → Tu s q * P B = P B * Tu s q
  /-- Proof of thm:floor for a Lax family (proof of thm:lax-family):
  `⟨x_k, T_{s,u}(k) e_k⟩ = Σ_m z^m (⟨j_0,b_{m-1}⟩ - ⟨j_0,b_m⟩)/χ`, `z = e^{-ik}`, `u ≠ 0`. -/
  overlap : ∀ (s : ℕ) (q : ℚ), 1 ≤ s → q ≠ 0 →
    ⟪x, Tu s q e⟫_ℂ = ∑' m : ℤ, Complex.exp (-(k : ℂ) * Complex.I) ^ m *
      (c.ovj s (q : ℝ) (m - 1) - c.ovj s (q : ℝ) m)

/-- The chain of a Lax family (as `Kpz.Chain`, with `I_k(ℝ) = ι`). -/
structure LChain (c : LConsts) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- `I_k`, the current spectral measure (def:SI), for every `k`. -/
  I : ℝ → Measure ℝ
  /-- `S_k`, the charge structure factor (def:SI), for every `k`. -/
  S : ℝ → Measure ℝ
  /-- The good wavevectors. -/
  good : Set ℝ
  ae_good : ∀ᵐ k, k ∈ good
  fib : ∀ k ∈ good, LFibre c H k (I k) (S k)
  /-- lem:ward: `S_k(ℝ) = 1`. -/
  S_prob : ∀ k, IsProbabilityMeasure (S k)
  /-- lem:ward for a Lax family (proof of thm:lax-family): `I_k(ℝ) = ι`. -/
  I_univ : ∀ k, I k univ = ENNReal.ofReal c.ι
  /-- eq:ward: `ω² dS_k = D_k² dI_k` for every `k`. -/
  ward : ∀ k, (S k).withDensity (fun ω => ENNReal.ofReal (ω ^ 2))
    = ENNReal.ofReal (Dk k ^ 2) • I k
  /-- lem:measures-everywhere, last sentence, for `B = 𝗑`. -/
  extend : ∀ (U : Set ℝ) (g : ℝ≥0∞), IsOpen U → (∀ᵐ k, I k U ≤ g) → ∀ k, I k U ≤ g
  /-- Proof of thm:floor: `m_1` is continuous in `k`. -/
  m1_cont : Continuous fun k => m1 (S k)
  /-- `c_t(x) = τ(q_x τ_t(q_0))/χ`. -/
  ct : ℝ → ℤ → ℝ
  ct_summable : ∀ t, Summable fun x : ℤ => (1 + (x : ℝ) ^ 2) * |ct t x|
  ct_sum : ∀ t, ∑' x : ℤ, ct t x = 1
  /-- lem:ward, real part: `∫ cos(ωt) dS_k = Σ_x cos(kx) c_t(x)`. -/
  fourier : ∀ k t, ∫ ω, Real.cos (ω * t) ∂(S k) = ∑' x : ℤ, Real.cos (k * x) * ct t x

end Kpz.LaxChain

set_option linter.unusedSectionVars false

namespace Kpz.LaxChain

/-- The constants of `LConsts` for the permutation chain with the constants `c` of Part I. -/
def toL (c : Consts) : LConsts where
  ι := 2
  ι_pos := two_pos
  ρ := rho c.d
  ρ_pos := rho_pos c.d
  ρ_lt_one := rho_lt_one c.d c.two_le_d
  A := 8
  A_pos := by norm_num
  CW := Real.sqrt 2
  CW_pos := by positivity
  p := ps c.d
  Cfr := 16
  p_nonneg := ps_nonneg c.d
  p_le_one := ps_le_one c.d
  p_le := ps_le_sixteen_div c.d
  Cstar := c.Cstar
  Cblk := c.Cblk
  eps0 := c.eps0
  Cloc := c.Cloc
  s0 := max c.s0 1
  Cstar_pos := c.Cstar_pos
  Cblk_nonneg := c.Cblk_nonneg
  eps0_pos := c.eps0_pos
  Cloc_pos := c.Cloc_pos
  one_le_s0 := le_max_right _ _
  κ := 1
  κ_pos := one_pos
  W := fun s => ((s : ℝ) + 1) ^ 2 / 4
  γ := gam c.d
  W_pos := fun s _ => by positivity
  W_half := fun s hs _ => by
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs
    nlinarith
  γ_nonneg := gam_nonneg c.d
  σ := 1 / 2
  Γ := 1 / ((c.d : ℝ) + 1)
  C8 := 1
  σ_pos := by norm_num
  Γ_pos := by positivity
  growth := fun s hs => by
    have h1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have hd : (0 : ℝ) ≤ c.d := Nat.cast_nonneg _
    constructor
    · have e : ((s : ℝ) + 1) ^ 2 / 4 - (1 / 2) ^ 2 * (s : ℝ) ^ 2 = (2 * s + 1) / 4 := by ring
      rw [e, abs_of_nonneg (by positivity)]
      linarith
    · unfold gam
      have e : (s : ℝ) * ((s : ℝ) + c.d) / ((c.d : ℝ) + 1) - 1 / ((c.d : ℝ) + 1) * (s : ℝ) ^ 2
          = s * c.d / (c.d + 1) := by field_simp; ring
      rw [e, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      nlinarith

lemma toL_ovj (c : Consts) (s : ℕ) (u : ℝ) (n : ℤ) : (toL c).ovj s u n = ovj c.d s u n := by
  unfold LConsts.ovj LConsts.Wu ovj Wu
  simp only [toL, mul_one]

/-- The floor constant of eq:lf-floor for the permutation chain is `b_d` of eq:floor. -/
lemma bL_toL (c : Consts) : (toL c).bL = bd c.d := by
  have h32 : (2 / 3 : ℝ) ^ ((3 : ℝ) / 2) = 2 / 3 * Real.sqrt (2 / 3) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
      Real.sqrt_eq_rpow]
  show (2 / 3 : ℝ) ^ ((3 : ℝ) / 2) * (1 / ((c.d : ℝ) + 1)) * Real.sqrt 1 / (1 / 2) ^ 2 = bd c.d
  rw [h32, Real.sqrt_one, bd]
  field_simp
  ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A fibre of Part I is a fibre of the Lax chain with the constants `toL c`. -/
def _root_.Kpz.Fibre.toL {c : Consts} {k : ℝ} {I S : Measure ℝ} (F : Fibre c H k I S) :
    LFibre (toL c) H k I S where
  x := F.x
  e := F.e
  P := F.P
  T := F.T
  Tu := F.Tu
  P_adj := F.P_adj
  P_univ := F.P_univ
  P_inter := F.P_inter
  P_union := F.P_union
  I_eq := F.I_eq
  S_eq := F.S_eq
  T_norm := F.T_norm
  T_comm := F.T_comm
  TP_comm := F.TP_comm
  window := fun s v hs hv => F.window s v ((le_max_right _ _).trans hs) hv
  one_row := fun s n hs hn => by
    have h := F.one_row s n ((le_max_left _ _).trans hs) ((le_max_right _ _).trans hs) hn
    have hρ : 0 ≤ rho c.d ^ n := pow_nonneg (rho_pos c.d).le n
    show _ ≤ 8 * rho c.d ^ n + 8 * alpha c.d s n
    linarith
  localize_mixed := fun G β Υ hG hβ hΥ hcost hle => by
    obtain ⟨R₀, hR₀, hR₀le, o, ho, hmix⟩ := F.localize_mixed G β Υ hG.valid hβ hΥ hcost hle
    refine ⟨R₀, hR₀, hR₀le, o, ho, fun s J n hs hJ hlam heps hn => ?_⟩
    have hs1 : 1 ≤ s := (le_max_right _ _).trans hs
    have h := hmix s J n hs1 hJ hlam heps hn
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg o))
    show _ ≤ 8 * rho c.d ^ n + c.Cblk * Real.sqrt ((R₀ : ℝ) + 1) * lam c R₀ s J ^ ((J : ℝ) / 2)
      + 8 * Real.sqrt R₀ * alpha c.d s n
    have hρ : 0 ≤ rho c.d ^ n := pow_nonneg (rho_pos c.d).le n
    have hα := alpha_nonneg c.d s n hs1
    have h2 : 2 * Real.sqrt 2 ≤ 8 := by
      have : Real.sqrt 2 ≤ 2 := by
        rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    have h3 : 2 * Real.sqrt (2 * R₀) ≤ 8 * Real.sqrt R₀ := by
      rw [Real.sqrt_mul (by norm_num), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
    have e1 := mul_le_mul_of_nonneg_right h2 hρ
    have e2 := mul_le_mul_of_nonneg_right h3 hα
    linarith
  Tu_norm := F.Tu_norm
  TuP_comm := F.TuP_comm
  overlap := fun s q hs _ => by
    rw [F.overlap s q hs]
    simp only [toL_ovj]

/-- A chain of Part I is a Lax chain with the constants `toL c`. -/
def _root_.Kpz.Chain.toL {c : Consts} (X : Chain c H) : LChain (toL c) H where
  I := X.I
  S := X.S
  good := X.good
  ae_good := X.ae_good
  fib := fun k hk => (X.fib k hk).toL
  S_prob := X.S_prob
  I_univ := fun k => by
    rw [X.I_univ k]
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2
    simp
  ward := X.ward
  extend := X.extend
  m1_cont := X.m1_cont
  ct := X.ct
  ct_summable := X.ct_summable
  ct_sum := X.ct_sum
  fourier := X.fourier

end Kpz.LaxChain
