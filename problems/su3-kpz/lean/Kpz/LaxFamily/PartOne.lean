import Kpz.LaxFamily.Mixed
import Kpz.LaxFamily.Assemble
import Kpz.LaxChain.Current
import Kpz.LaxChain.Endpoint
import Kpz.LaxChain.Floor
import Kpz.LaxChain.FreqMoments
import Kpz.LaxChain.FreqTail
import Kpz.LaxChain.Spatial
import Kpz.LaxChain.Transfer
import Kpz.Transport.BondRegular
import Kpz.Transport.MomentsCurrentTails
import Kpz.Transport.MomentsStatements
import Kpz.Transport.LogAverage
import Kpz.Transport.MomentumClocks
import Kpz.LaxFamily.Symmetries

/-!
# thm:lax-family: the conclusions of Part I for every two-eigenvalue Lax family

For a two-eigenvalue Lax family `F` (def:lax-family) with nonzero charge `y`, the chain with bond
`h` and charge `q = π_V(y)` satisfies the interface `LChain` of the abstract argument, with the
constants of the family (`lax_chain`): the measure-level fields from `chainData_of_setting`, at
every `k` with `D_k ≠ 0` the fibre fields from `laxFibreCore`, `T_comm` from `laxRow_comm`,
`one_row` from prop:one-row (`lax_one_row`), and `localize_mixed` from prop:localize-products
(`lax_localize`) with cor:mixed (`lax_mixed`).

The conclusions of Part I then hold for the chain of `F`, one theorem per result, stated with the
measures `I_k`, `S_k` and the correlations `c_t(x)` of the chain and the constants of `F`:
thm:current (`lax_current`), eq:endpoint (`lax_endpoint`), eq:lf-floor (`lax_floor_exact`,
`lax_floor`, with `b = (2/3)^{3/2}Γ√κ/σ²`, `lfB`), thm:freq-moments(iv) (`lax_freq_moments_iv`),
cor:freq-tail(iii) (`lax_freq_tail_iii`), thm:spatial (`lax_spatial`), cor:second-moment
(`lax_second_moment`) and thm:bond (`lax_bond`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix MeasureTheory Set Real
open scoped InnerProductSpace ENNReal

namespace Kpz.LaxFamily

open Kpz.Fibre Kpz.LaxChain Kpz.Rows Kpz.Setting

variable {N n : ℕ} {S : Setting N n} {ι : ℕ → Type} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)]
  [NeZero n]

/-- **The chain of every two-eigenvalue Lax family satisfies the interface of Part I** (proof of
thm:lax-family): there are chain constants `K` with `ι = ‖j_0‖²/χ` and an `LChain` with the
constants `toLConsts F hF hy K` whose measures and correlations are those of the chain with bond
`h` and charge `π_V(y)`. -/
theorem lax_chain (F : LaxData S ι) {y : Fin N → ℝ} (hF : IsLaxFamily y F) (hy : y ≠ 0) :
    ∃ K : ChainConsts, K.ι = (bondOf S).iota (S.V.act y) ∧
      ∃ X : LChain (toLConsts F hF hy K) (Kf n),
        X.I = (bondOf S).Ik (S.V.act y) ∧ X.S = (bondOf S).Sk (S.V.act y) ∧
        X.ct = (bondOf S).ct (S.V.act y) := by
  obtain ⟨ρ1, Cfr1, s1, hρ1, hρ1', hCfr1, hs1, h1row⟩ := lax_one_row F hF hy
  obtain ⟨ρ2, Cfr2, Cstar, eps0, Cblk, s2, hρ2, hρ2', hCfr2, hCs, heps, hCblk, hs2, hmix⟩ :=
    lax_mixed F hF hy
  obtain ⟨Cloc, hCloc, hloc⟩ := lax_localize F hF hy
  obtain ⟨s3, CW, hs3, hCW, hW⟩ := lax_window_chainConsts F hF hy
  set ι0 := (bondOf S).iota (S.V.act y) with hι0
  have hι := iota_bondOf_pos S y hy
  set Cfr := max Cfr1 Cfr2 with hCfr
  have hCfr0 : 0 ≤ Cfr := hCfr1.trans (le_max_left _ _)
  set p : ℕ → ℝ := fun s => min 1 (Cfr / (s : ℝ) ^ 2) with hp
  have hpmono : ∀ (C : ℝ) (s : ℕ), C ≤ Cfr → min 1 (C / (s : ℝ) ^ 2) ≤ p s := fun C s hC =>
    min_le_min_left _ (div_le_div_of_nonneg_right hC (by positivity))
  set ρ := max ρ1 ρ2 with hρ
  set A := 2 * ι0 + 2 * Real.sqrt ι0 with hA
  have hA1 : 2 * ι0 ≤ A := by have := Real.sqrt_nonneg ι0; linarith
  have hA2 : 2 * Real.sqrt ι0 ≤ A := by linarith
  let K : ChainConsts :=
    { ι := ι0
      ι_pos := hι
      ρ := ρ
      ρ_pos := hρ1.trans_le (le_max_left _ _)
      ρ_lt_one := max_lt hρ1' hρ2'
      A := A
      A_pos := by positivity
      CW := CW
      CW_pos := hCW
      p := p
      Cfr := Cfr
      p_nonneg := fun s => le_min zero_le_one (by positivity)
      p_le_one := fun s _ => min_le_left _ _
      p_le := fun s _ => min_le_right _ _
      Cstar := Cstar
      Cblk := Cblk
      eps0 := eps0
      Cloc := Cloc
      s0 := max s1 (max s2 s3)
      Cstar_pos := hCs
      Cblk_nonneg := hCblk
      eps0_pos := heps
      Cloc_pos := hCloc
      one_le_s0 := hs1.trans (le_max_left _ _) }
  have hK1 : ∀ s, K.s0 ≤ s → s1 ≤ s := fun s hs => (le_max_left _ _).trans hs
  have hK2 : ∀ s, K.s0 ≤ s → s2 ≤ s := fun s hs =>
    ((le_max_left _ _).trans (le_max_right _ _)).trans hs
  have hK3 : ∀ s, K.s0 ≤ s → s3 ≤ s := fun s hs =>
    ((le_max_right _ _).trans (le_max_right _ _)).trans hs
  have hWK : ∀ s : ℕ, K.s0 ≤ s →
      F.κ ≤ F.W s ∧ Real.sqrt (2 * F.γ s * F.W s / F.κ) ≤ K.CW * (s : ℝ) ^ 2 :=
    fun s hs => hW s (hK3 s hs)
  have hD := chainData_of_setting S y hy
  refine ⟨K, rfl,
    { I := (bondOf S).Ik (S.V.act y)
      S := (bondOf S).Sk (S.V.act y)
      good := {k | Dk k ≠ 0}
      ae_good := ae_Dk_ne_zero
      fib := fun k hk => (laxFibreCore F hF hy K hWK hk).toLFibre
        (fun s t hs ht => laxRow_comm F hF k hs ht) ?_ ?_
      S_prob := hD.S_prob
      I_univ := hD.I_univ
      ward := hD.ward
      extend := hD.extend
      m1_cont := hD.m1_cont
      ct := (bondOf S).ct (S.V.act y)
      ct_summable := hD.ct_summable
      ct_sum := hD.ct_sum
      fourier := hD.fourier }, rfl, rfl, rfl⟩
  · -- `one_row`
    intro s t hs ht
    have h := h1row A p hA1 s t k (hK1 s hs) (hpmono Cfr1 s (le_max_left _ _)) (min_le_left _ _)
    refine h.trans (add_le_add ?_ le_rfl)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ1.le (le_max_left _ _) t) (by positivity)
  · -- `localize_mixed`
    intro G β Υ hG hβ hΥ hcost hsΥ
    have hl := hloc k G β Υ hG.valid hβ hΥ hcost hsΥ
    obtain ⟨a, hl⟩ := hl
    obtain ⟨R, O, h2R, hRle, hO, hO0, hO1, herr⟩ := hl
    refine ⟨R, h2R, hRle, fibK k O, herr, fun s J t hs hJ hlam hJε _ => ?_⟩
    have h := hmix A p hA2 s J t R k (hK2 s hs) hJ h2R hlam hJε
      (hpmono Cfr2 s (le_max_right _ _)) (min_le_left _ _) (fibK k O) (fib_mem_HL k hO)
      (fib_noOneSite k hO hO1)
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have hρt : A * ρ2 ^ t ≤ A * ρ ^ t :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ2.le (le_max_right _ _) t) (by positivity)
    exact add_le_add (add_le_add hρt le_rfl) le_rfl

/-! ### The constants of the floor -/

/-- The floor constant `b = (2/3)^{3/2} Γ√κ/σ²` of eq:lf-floor. -/
def lfB (κ σ Γ : ℝ) : ℝ := (2 / 3 : ℝ) ^ ((3 : ℝ) / 2) * Γ * Real.sqrt κ / σ ^ 2

/-- The floor constant of the chain constants is `lfB κ σ Γ` for every `σ`, `Γ` with (R8). -/
lemma bL_toLConsts (F : LaxData S ι) {y : Fin N → ℝ} (hF : IsLaxFamily y F) (hy : y ≠ 0)
    (K : ChainConsts) {σ Γ C : ℝ}
    (h8 : ∀ s : ℕ, 1 ≤ s → |F.W s - σ ^ 2 * (s : ℝ) ^ 2| ≤ C * s ∧ |F.γ s - Γ * (s : ℝ) ^ 2| ≤ C * s) :
    (toLConsts F hF hy K).bL = lfB F.κ σ Γ := by
  have hg := (toLConsts F hF hy K).growth
  have hσ : (toLConsts F hF hy K).σ ^ 2 = σ ^ 2 :=
    growth_coeff_unique (f := F.W) (fun s hs => (hg s hs).1) (fun s hs => (h8 s hs).1)
  have hΓ : (toLConsts F hF hy K).Γ = Γ :=
    growth_coeff_unique (f := F.γ) (fun s hs => (hg s hs).2) (fun s hs => (h8 s hs).2)
  unfold LConsts.bL lfB
  rw [hσ, hΓ]
  rfl

/-! ### The conclusions of Part I -/

variable (F : LaxData S ι) {y : Fin N → ℝ} (hF : IsLaxFamily y F) (hy : y ≠ 0)
include hF hy

/-- **thm:current for every Lax family**: for `0 < α < 2/3` there is `C` with
`I_k([-v,v]) ≤ C v^α` for every `k` and `v > 0`. -/
theorem lax_current (α : ℝ) (hα0 : 0 < α) (hα : α < 2 / 3) :
    ∃ C : ℝ, ∀ k v : ℝ, 0 < v →
      ((bondOf S).Ik (S.V.act y) k (Icc (-v) v)).toReal ≤ C * v ^ α := by
  obtain ⟨K, -, X, hI, -, -⟩ := lax_chain F hF hy
  obtain ⟨C, hC⟩ := LaxChain.current (toLConsts F hF hy K) α hα0 hα
  exact ⟨C, fun k v hv => hI ▸ hC (Kf n) X k v hv⟩

/-- **eq:endpoint for every Lax family**: `I_k([-v,v]) ≤ C v^{2/3} e^{CΦ(log(1/v))}` for
`0 < v ≤ e^{-1}` and every `k`. -/
theorem lax_endpoint :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k v : ℝ, 0 < v → v ≤ Real.exp (-1) →
      ((bondOf S).Ik (S.V.act y) k (Icc (-v) v)).toReal
        ≤ C * v ^ ((2 : ℝ) / 3) * Real.exp (C * Phi (Real.log (1 / v))) := by
  obtain ⟨K, -, X, hI, -, -⟩ := lax_chain F hF hy
  obtain ⟨C, hC0, hC⟩ := LaxChain.endpoint (toLConsts F hF hy K)
  exact ⟨C, hC0, fun k v hv hv1 => hI ▸ hC (Kf n) X k v hv hv1⟩

/-- **eq:lf-floor, first inequality, for every Lax family**: for every `k`, `s ≥ 1` and real `u`,
`m_1(k) ≥ 2|u|κγ_s D_k² / (W √(κ² + W(W-κ)D_k²))`, `W = u² + W_s`. -/
theorem lax_floor_exact :
    ∀ (k : ℝ) (s : ℕ) (u : ℝ), 1 ≤ s →
      lfFloorRHS F.κ (F.W s) (F.γ s) u (Dk k) ≤ m1 ((bondOf S).Sk (S.V.act y) k) := by
  obtain ⟨K, -, X, -, hS, -⟩ := lax_chain F hF hy
  intro k s u hs
  exact hS ▸ LaxChain.floor_exact (toLConsts F hF hy K) (Kf n) X k s u hs

/-- **eq:lf-floor, second inequality, for every Lax family**: for `σ`, `Γ` as in (R8) there is `C`
with `m_1(k) ≥ b|k|^{3/2} - Ck²` for every `k`, `b = (2/3)^{3/2}Γ√κ/σ²`. -/
theorem lax_floor {σ Γ C₈ : ℝ}
    (h8 : ∀ s : ℕ, 1 ≤ s →
      |F.W s - σ ^ 2 * (s : ℝ) ^ 2| ≤ C₈ * s ∧ |F.γ s - Γ * (s : ℝ) ^ 2| ≤ C₈ * s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ,
      lfB F.κ σ Γ * |k| ^ ((3 : ℝ) / 2) - C * k ^ 2 ≤ m1 ((bondOf S).Sk (S.V.act y) k) := by
  obtain ⟨K, -, X, -, hS, -⟩ := lax_chain F hF hy
  obtain ⟨C, hC0, hC⟩ := LaxChain.floor (toLConsts F hF hy K)
  rw [bL_toLConsts F hF hy K h8] at hC
  exact ⟨C, hC0, fun k => hS ▸ hC (Kf n) X k⟩

/-- **thm:freq-moments(iv) for every Lax family**: with `b` as in `lax_floor`, there are `A ≥ 0`
and `D₀ > 0` with `∫_{|ω| < D_k^{3/2} e^{AΦ(log(1/D_k))}} |ω| dS_k ≥ (b/2) D_k^{3/2}` for
`0 < D_k ≤ D₀`. -/
theorem lax_freq_moments_iv {σ Γ C₈ : ℝ}
    (h8 : ∀ s : ℕ, 1 ≤ s →
      |F.W s - σ ^ 2 * (s : ℝ) ^ 2| ≤ C₈ * s ∧ |F.γ s - Γ * (s : ℝ) ^ 2| ≤ C₈ * s) :
    ∃ A D₀ : ℝ, 0 ≤ A ∧ 0 < D₀ ∧ ∀ k : ℝ, 0 < Dk k → Dk k ≤ D₀ →
      lfB F.κ σ Γ / 2 * Real.sqrt (Dk k) ^ 3 ≤
        ∫ ω in {ω : ℝ | |ω| < Real.sqrt (Dk k) ^ 3 *
          Real.exp (A * Phi (Real.log (1 / Dk k)))}, |ω| ∂((bondOf S).Sk (S.V.act y) k) := by
  obtain ⟨K, -, X, -, hS, -⟩ := lax_chain F hF hy
  obtain ⟨A, D₀, hA, hD₀, h⟩ := LaxChain.freq_moments_iv (toLConsts F hF hy K)
  rw [bL_toLConsts F hF hy K h8] at h
  exact ⟨A, D₀, hA, hD₀, fun k hk hk' => hS ▸ h (Kf n) X k hk hk'⟩

/-- **cor:freq-tail(iii) for every Lax family**: with `b` as in `lax_floor`, for `0 < a < b`,
`δ > 0`, `β > 0` and every `M`, `D_k^{-β} S_k{aD_k^{3/2} < |ω| < D_k^{3/2-δ}} ≥ M` for all small
`D_k > 0`. -/
theorem lax_freq_tail_iii {σ Γ C₈ : ℝ}
    (h8 : ∀ s : ℕ, 1 ≤ s →
      |F.W s - σ ^ 2 * (s : ℝ) ^ 2| ≤ C₈ * s ∧ |F.γ s - Γ * (s : ℝ) ^ 2| ≤ C₈ * s)
    {a δ β : ℝ} (ha : 0 < a) (hab : a < lfB F.κ σ Γ) (hδ : 0 < δ) (hβ : 0 < β) (M : ℝ) :
    ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ k : ℝ, 0 < Dk k → Dk k ≤ D₀ →
      M ≤ Dk k ^ (-β) * (((bondOf S).Sk (S.V.act y) k) {ω : ℝ | a * Real.sqrt (Dk k) ^ 3 < |ω| ∧
        |ω| < Dk k ^ (3 / 2 - δ)}).toReal := by
  obtain ⟨K, -, X, -, hS, -⟩ := lax_chain F hF hy
  rw [← bL_toLConsts F hF hy K h8] at hab
  obtain ⟨D₀, hD₀, h⟩ := LaxChain.freq_tail_iii (toLConsts F hF hy K) ha hab hδ hβ M
  exact ⟨D₀, hD₀, fun k hk hk' => hS ▸ h (Kf n) X k hk hk'⟩

/-- **thm:spatial for every Lax family**: there is `B ≥ 0` such that for `0 < p < 2` the spatial
moment `Σ_x |x|^p c_t(x)` lies between `l t^{2p/3} e^{-BΦ(log t)}` and `u t^{2p/3} e^{BΦ(log t)}`
for `t ≥ t₀`. -/
theorem lax_spatial :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℝ, 0 < p → p < 2 →
      ∃ l u t₀ : ℝ, 0 < l ∧ l ≤ u ∧ ∀ t : ℝ, t₀ ≤ t →
        l * t ^ (2 * p / 3) * Real.exp (-B * Phi (Real.log t))
          ≤ ∑' x : ℤ, |(x : ℝ)| ^ p * (bondOf S).ct (S.V.act y) t x ∧
        ∑' x : ℤ, |(x : ℝ)| ^ p * (bondOf S).ct (S.V.act y) t x
          ≤ u * t ^ (2 * p / 3) * Real.exp (B * Phi (Real.log t)) := by
  obtain ⟨K, -, X, -, -, hct⟩ := lax_chain F hF hy
  obtain ⟨B, hB, h⟩ := LaxChain.spatial_bounds (toLConsts F hF hy K)
  refine ⟨B, hB, fun p hp hp2 => ?_⟩
  obtain ⟨l, u, t₀, hl, hlu, h'⟩ := h p hp hp2
  refine ⟨l, u, t₀, hl, hlu, fun t ht => ?_⟩
  have := h' (Kf n) X t ht
  unfold spatialMoment at this
  rwa [hct] at this

/-- **cor:second-moment for every Lax family**: `Σ_x x² c_t(x) ≤ C t^{4/3} e^{CΦ(log t)}` for
`t ≥ e`. -/
theorem lax_second_moment :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, Real.exp 1 ≤ t →
      ∑' x : ℤ, (x : ℝ) ^ 2 * (bondOf S).ct (S.V.act y) t x
        ≤ C * t ^ ((4 : ℝ) / 3) * Real.exp (C * Phi (Real.log t)) := by
  obtain ⟨K, -, X, -, -, hct⟩ := lax_chain F hF hy
  obtain ⟨C, hC0, h⟩ := LaxChain.second_moment (toLConsts F hF hy K)
  refine ⟨C, hC0, fun t ht => ?_⟩
  have := h (Kf n) X t ht
  unfold LaxChain.X2 at this
  rwa [hct] at this

/-- **thm:bond for every Lax family**: there are `c₀ > 0`, `C`, `t₀` with
`c₀ t^{2/3} e^{-CΦ(log t)} ≤ X₁(t) ≤ C t^{2/3} e^{CΦ(log t)}` for `t ≥ t₀`,
`X₁(t) = Σ_x |x| c_t(x)`. -/
theorem lax_bond :
    ∃ c₀ C t₀ : ℝ, 0 < c₀ ∧ ∀ t : ℝ, t₀ ≤ t →
      c₀ * t ^ ((2 : ℝ) / 3) * Real.exp (-C * Phi (Real.log t))
        ≤ ∑' x : ℤ, |(x : ℝ)| * (bondOf S).ct (S.V.act y) t x ∧
      ∑' x : ℤ, |(x : ℝ)| * (bondOf S).ct (S.V.act y) t x
        ≤ C * t ^ ((2 : ℝ) / 3) * Real.exp (C * Phi (Real.log t)) := by
  obtain ⟨K, -, X, -, -, hct⟩ := lax_chain F hF hy
  obtain ⟨c₀, C, t₀, hc₀, h⟩ := LaxChain.bond (toLConsts F hF hy K)
  refine ⟨c₀, C, t₀, hc₀, fun t ht => ?_⟩
  have := h (Kf n) X t ht
  unfold LaxChain.X1 at this
  rwa [hct] at this


/-! ### lem:current-moments, thm:freq-moments, cor:freq-tail and prop:log-average -/

/-- **The chain of every Lax family is regular**: lem:current-moments(i) with the constants
`momentConst M_h ι` and the weak continuity of `k ↦ I_k`. -/
theorem lax_regular : ∃ K : ChainConsts, K.ι = (bondOf S).iota (S.V.act y) ∧
    ∃ X : LChain (toLConsts F hF hy K) (Kf n),
      X.Regular (Bond.momentConst (bondOf S).M ((bondOf S).iota (S.V.act y))) ∧
      X.I = (bondOf S).Ik (S.V.act y) ∧ X.S = (bondOf S).Sk (S.V.act y) ∧
      X.ct = (bondOf S).ct (S.V.act y) := by
  obtain ⟨K, hK, X, hI, hS, hct⟩ := lax_chain F hF hy
  exact ⟨K, hK, X, (bondOf S).regular (bondOf_conserves S y hy) (S.V.act_herm y)
    (S.V.act_ne_zero S.cV_pos y hy) (c := toLConsts F hF hy K) hK X hI, hI, hS, hct⟩

/-- **lem:current-moments(i) for every Lax family**: `sup_k ∫ ω^{2n} dI_k < ∞`. -/
theorem lax_current_moments_i (m : ℕ) : ∃ C : ℝ, ∀ k : ℝ,
    Integrable (fun ω : ℝ => |ω| ^ (2 * m)) ((bondOf S).Ik (S.V.act y) k) ∧
      (∫ ω : ℝ, |ω| ^ (2 * m) ∂((bondOf S).Ik (S.V.act y) k)) ≤ C :=
  ⟨_, fun k => (bondOf S).current_even_moment_bound (bondOf_conserves S y hy) (S.V.act_herm y)
    (S.V.act_ne_zero S.cV_pos y hy) m k⟩

/-- **lem:current-moments(ii) for every Lax family**: `I_k({0}) = 0` for every `k`. -/
theorem lax_current_zero_null (k : ℝ) : (bondOf S).Ik (S.V.act y) k {0} = 0 := by
  obtain ⟨K, -, X, hI, -, -⟩ := lax_chain F hF hy
  exact hI ▸ LaxChain.current_zero_null X k

/-- **lem:current-moments(iii) for every Lax family**: `I_k({a < |ω| < b}) ≥ ι/2` for every `k`. -/
theorem lax_current_annulus : ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ k : ℝ,
    (bondOf S).iota (S.V.act y) / 2 ≤ ((bondOf S).Ik (S.V.act y) k {ω : ℝ | a < |ω| ∧ |ω| < b}).toReal := by
  obtain ⟨K, hK, X, hR, hI, -, -⟩ := lax_regular F hF hy
  obtain ⟨a, b, ha, hab, h⟩ := LaxChain.current_annulus (toLConsts F hF hy K) _
  refine ⟨a, b, ha, hab, fun k => ?_⟩
  have h' := h (Kf n) X hR k
  rw [hI] at h'
  exact (show (toLConsts F hF hy K).ι = _ from hK) ▸ h'

/-- **lem:current-moments(iv) for every Lax family**. -/
theorem lax_current_inverse_tails {α : ℝ} (hα : 0 < α) (hα' : α < 2/3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k h : ℝ, 0 < h →
    (∫ ω in {ω : ℝ | h ≤ |ω|}, |ω|⁻¹ ∂((bondOf S).Ik (S.V.act y) k)) ≤ C * h ^ (α - 1) ∧
    (∫ ω in {ω : ℝ | h ≤ |ω|}, (ω ^ 2)⁻¹ ∂((bondOf S).Ik (S.V.act y) k)) ≤ C * h ^ (α - 2) := by
  obtain ⟨K, -, X, hI, -, -⟩ := lax_chain F hF hy
  obtain ⟨C, hC, h⟩ := LaxChain.current_inverse_tails (toLConsts F hF hy K) hα hα'
  exact ⟨C, hC, fun k => hI ▸ h (Kf n) X k⟩

/-- **lem:current-moments(v) for every Lax family**: for `t ≥ 1`,
`2(1 - C(k,t)) = D_k² ∫ κ_t dI_k ≤ M D_k² t^{2-α}`, `C(k,t) = Σ_x cos(kx) c_t(x)`. -/
theorem lax_current_departure_power {α : ℝ} (hα : 0 < α) (hα' : α < 2/3) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k t : ℝ, 1 ≤ t →
      2 * (1 - ∑' x : ℤ, Real.cos (k * x) * (bondOf S).ct (S.V.act y) t x)
        = Dk k ^ 2 * ∫ ω, Kpz.ZeroMomentum.kernT t ω ∂((bondOf S).Ik (S.V.act y) k) ∧
      2 * (1 - ∑' x : ℤ, Real.cos (k * x) * (bondOf S).ct (S.V.act y) t x)
        ≤ M * Dk k ^ 2 * t ^ (2 - α) := by
  obtain ⟨K, -, X, hI, -, hct⟩ := lax_chain F hF hy
  obtain ⟨M, hM, h⟩ := LaxChain.current_departure_power (toLConsts F hF hy K) hα hα'
  refine ⟨M, hM, fun k t ht => ?_⟩
  have h' := h (Kf n) X k t ht
  unfold LaxChain.Ckt at h'
  rw [hI, hct] at h'
  exact h'

/-- **lem:current-moments(vi) for every Lax family**. -/
theorem lax_current_inverse_endpoint : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ,
    (∀ h : ℝ, 0 < h → h ≤ Real.exp (-1) →
      (∫ ω in {ω : ℝ | h ≤ |ω|}, |ω|⁻¹ ∂((bondOf S).Ik (S.V.act y) k))
        ≤ C * h ^ (-(1 : ℝ) / 3) * Real.exp (C * Phi (Real.log (1 / h))) ∧
      (∫ ω in {ω : ℝ | h ≤ |ω|}, (ω ^ 2)⁻¹ ∂((bondOf S).Ik (S.V.act y) k))
        ≤ C * h ^ (-(4 : ℝ) / 3) * Real.exp (C * Phi (Real.log (1 / h)))) ∧
    ∀ t : ℝ, Real.exp 1 ≤ t →
      1 - ∑' x : ℤ, Real.cos (k * x) * (bondOf S).ct (S.V.act y) t x
        ≤ C * Dk k ^ 2 * t ^ ((4 : ℝ) / 3) * Real.exp (C * Phi (Real.log t)) := by
  obtain ⟨K, -, X, hI, -, hct⟩ := lax_chain F hF hy
  obtain ⟨C, hC, h⟩ := LaxChain.current_inverse_endpoint (toLConsts F hF hy K)
  refine ⟨C, hC, fun k => ?_⟩
  have h' := h (Kf n) X k
  unfold LaxChain.Ckt at h'
  rw [hI, hct] at h'
  exact h'

/-- **thm:freq-moments(i) for every Lax family**: with `b` as in `lax_floor`, for `δ, η > 0`,
`∫_{0<|ω|<D_k^{3/2-δ}} |ω| dS_k ≥ (b - η) D_k^{3/2}` for all small `D_k > 0`. -/
theorem lax_freq_moments_i {σ Γ C₈ : ℝ}
    (h8 : ∀ s : ℕ, 1 ≤ s →
      |F.W s - σ ^ 2 * (s : ℝ) ^ 2| ≤ C₈ * s ∧ |F.γ s - Γ * (s : ℝ) ^ 2| ≤ C₈ * s)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ k : ℝ, 0 < Dk k → Dk k ≤ D₀ →
      (lfB F.κ σ Γ - η) * Real.sqrt (Dk k) ^ 3 ≤
        ∫ ω in {ω : ℝ | 0 < |ω| ∧ |ω| < Dk k ^ (3 / 2 - δ)}, |ω| ∂((bondOf S).Sk (S.V.act y) k) := by
  obtain ⟨K, -, X, -, hS, -⟩ := lax_chain F hF hy
  obtain ⟨D₀, hD₀, h⟩ := LaxChain.freq_moments_i (toLConsts F hF hy K) hδ hη
  rw [bL_toLConsts F hF hy K h8] at h
  exact ⟨D₀, hD₀, fun k hk hk' => hS ▸ h (Kf n) X k hk hk'⟩

/-- **thm:freq-moments(ii) for every Lax family**: `log m_p(k)/log|k| → min(3p/2, 2)`. -/
theorem lax_freq_moment_log_limit {p : ℝ} (hp : 0 < p) :
    Filter.Tendsto (fun k => Real.log (Transport.freqMoment ((bondOf S).Sk (S.V.act y) k) p) / Real.log |k|)
      (nhdsWithin 0 {0}ᶜ) (nhds (min (3 * p / 2) 2)) := by
  obtain ⟨K, -, X, hR, -, hS, -⟩ := lax_regular F hF hy
  exact hS ▸ LaxChain.freq_moment_log_limit _ _ hp X hR

/-- **thm:freq-moments(iii) for every Lax family**: for `p > 4/3`,
`m_p(k)/D_k² → ∫_{ω ≠ 0} |ω|^{p-2} dI_0 > 0`. -/
theorem lax_freq_moment_limit {p : ℝ} (hp : 4/3 < p) :
    Integrable (fun ω : ℝ => |ω| ^ (p - 2)) ((bondOf S).Ik (S.V.act y) 0) ∧
    0 < ∫ ω in {0}ᶜ, |ω| ^ (p - 2) ∂((bondOf S).Ik (S.V.act y) 0) ∧
    Filter.Tendsto (fun k => Transport.freqMoment ((bondOf S).Sk (S.V.act y) k) p / Dk k ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds (∫ ω in {0}ᶜ, |ω| ^ (p - 2) ∂((bondOf S).Ik (S.V.act y) 0))) := by
  obtain ⟨K, -, X, hR, hI, hS, -⟩ := lax_regular F hF hy
  have h := LaxChain.freq_moment_limit _ _ hp X hR
  rw [hI, hS] at h
  exact h

/-- **thm:freq-moments(v) for every Lax family**: the three moment regimes. -/
theorem lax_freq_moment_regimes : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
    ∀ p : ℝ, 0 < p → ∃ l u : ℝ, 0 < l ∧ l ≤ u ∧ ∀ᶠ k in nhdsWithin (0:ℝ) {0}ᶜ,
      l * Dk k ^ (min (3 * p / 2) 2) * (if p < 1 then Real.exp (-A * Phi (Transport.waveLog k)) else 1)
        ≤ Transport.freqMoment ((bondOf S).Sk (S.V.act y) k) p ∧
      Transport.freqMoment ((bondOf S).Sk (S.V.act y) k) p
        ≤ u * Dk k ^ (min (3 * p / 2) 2) * (if p ≤ 4/3 then Real.exp (B * Phi (Transport.waveLog k)) else 1) := by
  obtain ⟨K, -, X, hR, -, hS, -⟩ := lax_regular F hF hy
  obtain ⟨A, B, hA, hB, T⟩ := LaxChain.freq_moment_regimes (toLConsts F hF hy K) _
  refine ⟨A, B, hA, hB, fun p hp => ?_⟩
  obtain ⟨l, u, hl, hlu, h⟩ := T p hp
  exact ⟨l, u, hl, hlu, h.mono fun k hk => hS ▸ hk (Kf n) X hR⟩

/-- **cor:freq-tail(i) for every Lax family**: `S_k{|ω| ≥ h} ≤ C D_k² h^{-4/3} e^{CΦ(log(1/h))}` for
`0 < h ≤ e^{-1}`. -/
theorem lax_freq_tail_i : ∃ C : ℝ, 0 ≤ C ∧ ∀ k h : ℝ, 0 < h → h ≤ Real.exp (-1) →
    (((bondOf S).Sk (S.V.act y) k) {ω : ℝ | h ≤ |ω|}).toReal
      ≤ C * Dk k ^ 2 * h ^ (-(4 : ℝ) / 3) * Real.exp (C * Phi (Real.log (1 / h))) := by
  obtain ⟨K, -, X, -, hS, -⟩ := lax_chain F hF hy
  obtain ⟨C, hC, h⟩ := LaxChain.tail_probability (toLConsts F hF hy K)
  exact ⟨C, hC, fun k => hS ▸ h (Kf n) X k⟩

/-- **cor:freq-tail(ii) for every Lax family**: for `0 < δ < 3/2`, `S_k{|ω| ≥ D_k^{3/2-δ}} → 0`, and
for `q < 1` the `q`-quantile of `|ω|` under `S_k` is at most `D_k^{3/2-δ}` for all small `D_k > 0`. -/
theorem lax_freq_tail_ii {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 3 / 2) :
    Filter.Tendsto (fun k => (((bondOf S).Sk (S.V.act y) k) {ω : ℝ | Dk k ^ (3 / 2 - δ) ≤ |ω|}).toReal)
      (nhdsWithin 0 {0}ᶜ) (nhds 0) ∧
    ∀ q : ℝ, q < 1 → ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ k : ℝ, 0 < Dk k → Dk k ≤ D₀ →
      q ≤ (((bondOf S).Sk (S.V.act y) k) {ω : ℝ | |ω| ≤ Dk k ^ (3 / 2 - δ)}).toReal := by
  obtain ⟨K, -, X, -, hS, -⟩ := lax_chain F hF hy
  refine ⟨hS ▸ LaxChain.tail_decay_tendsto X hδ hδ', fun q hq => ?_⟩
  obtain ⟨D₀, hD₀, h⟩ := LaxChain.quantile_bound (toLConsts F hF hy K) hδ hδ' hq
  exact ⟨D₀, hD₀, fun k hk hk' => hS ▸ h (Kf n) X k hk hk'⟩

/-- **cor:freq-tail(iv) for every Lax family**: if the laws of `|ω|/D_k^z` under `S_k` converge
weakly along `k_j → 0` to a law with mass on `(0, ∞)` and have a bounded moment of some positive
order, then `z = 3/2`. -/
theorem lax_freq_scaling_rigidity {z : ℝ} (hz : 0 < z) {ks : ℕ → ℝ}
    (hk : Filter.Tendsto ks Filter.atTop (nhdsWithin 0 {0}ᶜ)) {ν : ProbabilityMeasure ℝ}
    (hν : Filter.Tendsto (fun j => ((bondOf S).SkP (S.V.act_herm y) (S.V.act_ne_zero S.cV_pos y hy)
      (S.V.trace_act y) (ks j)).map (fun ω : ℝ => |ω| / Dk (ks j) ^ z)) Filter.atTop (nhds ν))
    (hpos : 0 < (ν : Measure ℝ) (Ioi 0)) (hbounded : ∃ p M : ℝ, 0 < p ∧ ∀ j : ℕ,
      (∫ w : ℝ, |w| ^ p ∂(((bondOf S).SkP (S.V.act_herm y) (S.V.act_ne_zero S.cV_pos y hy)
        (S.V.trace_act y) (ks j)).map (fun ω : ℝ => |ω| / Dk (ks j) ^ z) : Measure ℝ)) ≤ M) :
    z = 3 / 2 := by
  obtain ⟨K, -, X, hR, -, hS, -⟩ := lax_regular F hF hy
  have e : ∀ w k, ((bondOf S).SkP (S.V.act_herm y) (S.V.act_ne_zero S.cV_pos y hy)
      (S.V.trace_act y) k).map (fun ω : ℝ => |ω| / Dk k ^ w) = X.scaledLaw w k := fun w k => by
    apply Subtype.ext
    show ((bondOf S).Sk (S.V.act y) k).map _ = (X.S k).map _
    rw [hS]
  simp_rw [e] at hν hbounded
  exact LaxChain.freq_scaling_rigidity _ _ X hR hz hk hν hpos hbounded

/-- **prop:log-average for every Lax family**: with `b` as in `lax_floor`, for `3/2 ≤ p < 2` and
`r = 2p/3`, along every filter with `S, T → ∞`, `S < T` eventually and
`Φ(log T)/log(T/S) → 0`, the `liminf` of the logarithmic time average of `t^{-r} X_p(t)` is at least
`2 a_r b^r/(3 a_p)`. -/
theorem lax_log_average {σ Γ C₈ : ℝ}
    (h8 : ∀ s : ℕ, 1 ≤ s →
      |F.W s - σ ^ 2 * (s : ℝ) ^ 2| ≤ C₈ * s ∧ |F.γ s - Γ * (s : ℝ) ^ 2| ≤ C₈ * s)
    {p r : ℝ} (hp : 3/2 ≤ p) (hp' : p < 2) (hr : r = 2 * p / 3)
    {J : Type*} {f : Filter J} [f.NeBot] {Sf T : J → ℝ} (hS : Filter.Tendsto Sf f Filter.atTop)
    (hT : Filter.Tendsto T f Filter.atTop) (hST : ∀ᶠ i in f, Sf i < T i)
    (hΦ : Filter.Tendsto (fun i => Phi (Real.log (T i)) / Real.log (T i / Sf i)) f (nhds 0)) :
    ((2 * Transport.momentNormalizer r * (lfB F.κ σ Γ) ^ r / (3 * Transport.momentNormalizer p) : ℝ) : EReal) ≤
      Filter.liminf (fun i => (((∫ u in Ioc (Sf i) (T i),
        (∑' x : ℤ, |(x : ℝ)| ^ p * (bondOf S).ct (S.V.act y) u x) / u ^ r / u) /
          Real.log (T i / Sf i) : ℝ) : EReal)) f := by
  obtain ⟨K, -, X, -, -, hct⟩ := lax_chain F hF hy
  have h := LaxChain.spatial_log_average (toLConsts F hF hy K) hp hp' hr hS hT hST hΦ (Kf n) X
  rw [bL_toLConsts F hF hy K h8, hct] at h
  exact h

/-! ### thm:clocks

`A(k,T) = T⁻¹ ∫_0^T (1 - C(k,t)) dt` with `C(k,t) = Σ_x cos(kx) c_t(x)`. -/

/-- **thm:clocks(i) for every Lax family**: for `0 < δ < 3/2` there is `C > 0` with
`A(k,T) ≥ C min(D_k³T², D_k^δ)` for all small `k ≠ 0` and all `T > 0`. -/
theorem lax_clocks_i {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 3 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in nhdsWithin (0:ℝ) {0}ᶜ, ∀ T : ℝ, 0 < T →
      C * min (Dk k ^ 3 * T ^ 2) (Dk k ^ δ) ≤
        (∫ t in Ioc 0 T, (1 - ∑' x : ℤ, Real.cos (k * x) * (bondOf S).ct (S.V.act y) t x)) / T := by
  obtain ⟨K, -, X, -, -, hct⟩ := lax_chain F hF hy
  obtain ⟨C, hC, h⟩ := LaxChain.momentum_clock_all_times (toLConsts F hF hy K) hδ hδ'
  refine ⟨C, hC, h.mono fun k hk T hT => ?_⟩
  have h' := hk (Kf n) X T hT
  unfold LChain.averageDeparture LaxChain.Ckt at h'
  rwa [hct] at h'

/-- **thm:clocks(ii) for every Lax family**: for `1 < r < 2`, `A(k,|k|^{-r})/(k²|k|^{-r}) → ∞`. -/
theorem lax_clocks_ii {r : ℝ} (hr : 1 < r) (hr' : r < 2) :
    Filter.Tendsto (fun k : ℝ => (∫ t in Ioc 0 (|k| ^ (-r)),
        (1 - ∑' x : ℤ, Real.cos (k * x) * (bondOf S).ct (S.V.act y) t x)) / |k| ^ (-r) /
          (k ^ 2 * |k| ^ (-r))) (nhdsWithin 0 {0}ᶜ) Filter.atTop := by
  obtain ⟨K, -, X, -, -, hct⟩ := lax_chain F hF hy
  have h := LaxChain.momentum_clock_superdiffusive _ X hr hr'
  unfold LChain.averageDeparture LaxChain.Ckt at h
  rwa [hct] at h

/-- **thm:clocks(iii) for every Lax family**: for every `θ₀ > 0` there are `C > 0`, `A ≥ 0` with
`A(k,T) ≥ C exp(-AΦ(log(1/D_k)))` for all small `k ≠ 0` and all `T` with `T D_k^{3/2} ≥ θ₀`
(this contains `T = θD_k^{-3/2}`, `(2/π)^{3/2} ≤ θ ≤ 1`, and `T = |k|^{-3/2}`). -/
theorem lax_clocks_iii {θ₀ : ℝ} (hθ : 0 < θ₀) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∀ᶠ k in nhdsWithin (0:ℝ) {0}ᶜ, ∀ T : ℝ,
      θ₀ ≤ T * Transport.freqScale k →
      C * Real.exp (-A * Phi (Transport.waveLog k)) ≤
        (∫ t in Ioc 0 T, (1 - ∑' x : ℤ, Real.cos (k * x) * (bondOf S).ct (S.V.act y) t x)) / T := by
  obtain ⟨K, -, X, -, -, hct⟩ := lax_chain F hF hy
  obtain ⟨C, A, hC, hA, h⟩ := LaxChain.momentum_clock_critical (toLConsts F hF hy K) hθ
  refine ⟨C, A, hC, hA, h.mono fun k hk T hT => ?_⟩
  have h' := hk (Kf n) X T hT
  unfold LChain.averageDeparture LaxChain.Ckt at h'
  rwa [hct] at h'

/-- **thm:clocks(iii), growth, for every Lax family**: if `T(k) D_k^{3/2} ≥ θ₀ > 0` for small `k`,
then `A(k,T(k))/|k|^β → ∞` for every `β > 0`. -/
theorem lax_clocks_iii_growth {β θ₀ : ℝ} (hβ : 0 < β) (hθ : 0 < θ₀) {T : ℝ → ℝ}
    (hT : ∀ᶠ k in nhdsWithin (0:ℝ) {0}ᶜ, θ₀ ≤ T k * Transport.freqScale k) :
    Filter.Tendsto (fun k : ℝ => (∫ t in Ioc 0 (T k),
        (1 - ∑' x : ℤ, Real.cos (k * x) * (bondOf S).ct (S.V.act y) t x)) / T k / |k| ^ β)
      (nhdsWithin 0 {0}ᶜ) Filter.atTop := by
  obtain ⟨K, -, X, -, -, hct⟩ := lax_chain F hF hy
  have h := LaxChain.momentum_clock_critical_growth _ X hβ hθ hT
  unfold LChain.averageDeparture LaxChain.Ckt at h
  rwa [hct] at h

/-! ### thm:wall (i) -/

/-- **thm:wall (i) for every Lax family**: `∂_μ 𝒫_μ(t)|_{μ=0} = χ X_1(t)` (`setting_wall`) lies
between `χ a t^{2/3} e^{-CΦ(log t)}` and `χ C t^{2/3} e^{CΦ(log t)}` for `t ≥ t₀`. -/
theorem lax_wall_i : ∃ a C t₀ : ℝ, 0 < a ∧ ∀ t : ℝ, t₀ ≤ t →
    Kpz.CurrentBound.chi (S.V.act y) * (a * t ^ ((2 : ℝ) / 3) * Real.exp (-C * Phi (Real.log t)))
      ≤ deriv (Kpz.Experiment.polarization (bondOf S) (S.V.act y) t) 0 ∧
    deriv (Kpz.Experiment.polarization (bondOf S) (S.V.act y) t) 0
      ≤ Kpz.CurrentBound.chi (S.V.act y) * (C * t ^ ((2 : ℝ) / 3) * Real.exp (C * Phi (Real.log t))) := by
  obtain ⟨a, C, t₀, ha, h⟩ := lax_bond F hF hy
  refine ⟨a, C, t₀, ha, fun t ht => ?_⟩
  have hχ := (Kpz.CurrentBound.chi_pos (S.V.act_herm y) (S.V.act_ne_zero S.cV_pos y hy)).le
  rw [(setting_wall hy t).2.deriv]
  exact ⟨mul_le_mul_of_nonneg_left (h t ht).1 hχ, mul_le_mul_of_nonneg_left (h t ht).2 hχ⟩

end Kpz.LaxFamily
