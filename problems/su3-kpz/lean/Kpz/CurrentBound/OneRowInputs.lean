import Kpz.CurrentBound.ColumnCore
import Kpz.CurrentBound.BondCurrent

/-!
# Finite inputs of prop:one-row and cor:mixed

Normalized pairing on `Alg_I`: `⟨A, B⟩ = d^{-r} Tr(A^* B)`, `nrm = nrmA`.

* `pair_le`: `|⟨A, B⟩| ≤ nrm A nrm B`; `nrmA_padR`: `nrm(O ⊗ 1) = nrm O`.
* `Mc_univ_Ac`, `Tc_Ac_le`, `Tc_iter_Ac_le`: on the adjoint component `𝒜_I` (`I` = all `r` sites,
  `2r < s`), `‖𝒯_I Y‖ ≤ (|c_d| + 4r/√(s+1)) ‖Y‖` (lem:coherent-channel + lem:adjoint-scalar, as in
  the proof of prop:one-row) and hence `‖𝒯_I^n Y‖ ≤ (|c_d| + 4r/√(s+1))^n ‖Y‖`.
* `one_row_input`: `I = [-1, 1]` (Lean `Fin 3`), `s ≥ s₀(d)`, any bond `{y, y+1} ⊂ I`:
  `|⟨O, 𝒯_I^n S^y x⟩| ≤ √2 ρ_d^n nrm O` (`≤ 2ρ_d^n nrm O`; for `O = S^{-1}x` this is the
  manuscript's `2ρ_d^n`).
* `colCoefM1`: the coefficient `a_{-1}`; `mixed_coef_le`: `|a_m| ≤ nrm O (√2 ρ_d^n + C√r λ^{J/2})`
  for `m ∈ {-1, 0}` under the hypotheses of prop:block for `r = R₀ + 1`; `mixed_input`: together
  with lem:column, `|a_{-1}| + |a_0| + |Σ_{m≥1} a_m ζ^m| ≤ nrm O (2√2 ρ_d^n + 2C√r λ^{J/2}
  + 2√(2R) α_n)` for `|ζ| < 1`.
-/

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker

namespace Kpz.CurrentBound

open Kpz.Rows.Finite

open Kpz.Lax

variable {d : ℕ} [NeZero d]

/-! ### Normalized pairings -/

lemma pair_le {r : ℕ} (A B : Matrix (Cfg d r) (Cfg d r) ℂ) :
    ‖((d : ℂ) ^ r)⁻¹ * trace (Aᴴ * B)‖ ≤ nrmA A * nrmA B := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hpos : 0 < Real.sqrt ((d : ℝ) ^ r) := Real.sqrt_pos.mpr (pow_pos hd0 r)
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, nrmA_eq, nrmA_eq]
  have h := norm_trace_le A B
  have e2 : hn A / Real.sqrt ((d : ℝ) ^ r) * (hn B / Real.sqrt ((d : ℝ) ^ r))
      = ((d : ℝ) ^ r)⁻¹ * (hn A * hn B) := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (pow_pos hd0 r).le, div_eq_mul_inv, mul_comm]
  rw [e2]
  exact mul_le_mul_of_nonneg_left h (by positivity)

lemma nrmA_padR {R k : ℕ} (O : Matrix (Cfg d R) (Cfg d R) ℂ) :
    nrmA (padR k O) = nrmA O := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  unfold nrmA
  rw [padR, conjTranspose_embA, ← map_mul, trace_embA]
  have e : ((Fintype.card (Cfg d k) : ℂ)) = (((d : ℝ) ^ k : ℝ) : ℂ) := by simp
  rw [e, Complex.re_ofReal_mul, pow_add]
  congr 1
  field_simp <;> ring

/-! ### The channel on the adjoint component -/

section Adj

variable {s r : ℕ}

lemma Mc_univ_Ac (hs : 2 ≤ s) (hr : 2 * r < s) {z : Matrix (Big d s r) (Big d s r) ℂ}
    (hz : z ∈ Ac d s r) :
    Mc (s := s) univ (ptrA z) = ((cd d : ℝ) : ℂ) • ptrA z := by
  have hS : 2 * (univ : Finset (Fin r)).card < s := by simpa using hr
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Φ, hΦ, q, hq, rfl⟩ := hx
    refine Mc_adj hs univ hS (ptrAL ∘ₗ Φ) (fun g hg q => ?_)
      (fun q j hj => absurd (Finset.mem_univ j) hj) hq
    show ptrA (Φ (g * q * gᴴ)) = tp g * ptrA (Φ q) * tp gᴴ
    rw [hΦ.2 g hg q]
    have hW : Φ q = siteHom (SymIdx d s) (Cfg d r) (ptrA (Φ q)) := VComm_eq_siteHom (hΦ.1 q)
    conv_lhs => rw [hW]
    unfold Gs
    rw [← map_mul, ← map_mul, ptrA_siteHom]
  | zero =>
    rw [ptrA_zero, smul_zero]
    have := Mc_smul (d := d) (s := s) (univ : Finset (Fin r)) 0 (0 : Matrix (Cfg d r) (Cfg d r) ℂ)
    rwa [zero_smul, zero_smul] at this
  | add x y _ _ hx hy =>
    rw [ptrA_add, Mc_add, hx, hy, smul_add]
  | smul a x _ hx =>
    rw [ptrA_smul, Mc_smul, hx, smul_comm]

/-- `‖𝒯_I Y‖ ≤ (|c_d| + 4r/√(s+1)) ‖Y‖` on the adjoint component (proof of prop:one-row). -/
lemma Tc_Ac_le (hs : 2 ≤ s) (hr : 2 * r < s) {Y : Matrix (Cfg d r) (Cfg d r) ℂ}
    (hY : siteHom (SymIdx d s) (Cfg d r) Y ∈ Ac d s r) :
    hn (Tc (s := s) univ Y) ≤ (|cd d| + 4 * r / Real.sqrt ((s : ℝ) + 1)) * hn Y := by
  have hM := Mc_univ_Ac hs hr hY
  rw [ptrA_siteHom] at hM
  have hc := coh_channel (d := d) (s := s) (univ : Finset (Fin r)) (by simpa using hr) Y
  rw [Finset.card_univ, Fintype.card_fin] at hc
  have e : Tc (s := s) univ Y = (Tc (s := s) univ Y - Mc (s := s) univ Y)
      + ((cd d : ℝ) : ℂ) • Y := by rw [hM]; abel
  rw [e]
  have h2 : hn (((cd d : ℝ) : ℂ) • Y) = |cd d| * hn Y := by
    rw [hn_smul, Complex.norm_real, Real.norm_eq_abs]
  calc hn ((Tc (s := s) univ Y - Mc (s := s) univ Y) + ((cd d : ℝ) : ℂ) • Y)
      ≤ hn (Tc (s := s) univ Y - Mc (s := s) univ Y) + hn (((cd d : ℝ) : ℂ) • Y) := hn_add_le _ _
    _ ≤ 4 * r / Real.sqrt ((s : ℝ) + 1) * hn Y + |cd d| * hn Y := by rw [h2]; linarith
    _ = _ := by ring

lemma siteHom_Tc_Ac {Y : Matrix (Cfg d r) (Cfg d r) ℂ}
    (hY : siteHom (SymIdx d s) (Cfg d r) Y ∈ Ac d s r) :
    siteHom (SymIdx d s) (Cfg d r) (Tc (s := s) univ Y) ∈ Ac d s r := by
  rw [← chan_site]; exact Ac_chan univ hY

lemma Tc_iter_Ac_le (hs : 2 ≤ s) (hr : 2 * r < s) (n : ℕ) {Y : Matrix (Cfg d r) (Cfg d r) ℂ}
    (hY : siteHom (SymIdx d s) (Cfg d r) Y ∈ Ac d s r) :
    hn ((Tc (s := s) univ)^[n] Y)
      ≤ (|cd d| + 4 * r / Real.sqrt ((s : ℝ) + 1)) ^ n * hn Y := by
  induction n generalizing Y with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have hk : 0 ≤ |cd d| + 4 * r / Real.sqrt ((s : ℝ) + 1) := by positivity
    calc hn ((Tc (s := s) univ)^[n] (Tc (s := s) univ Y))
        ≤ (|cd d| + 4 * r / Real.sqrt ((s : ℝ) + 1)) ^ n * hn (Tc (s := s) univ Y) :=
          ih (siteHom_Tc_Ac hY)
      _ ≤ (|cd d| + 4 * r / Real.sqrt ((s : ℝ) + 1)) ^ n
          * ((|cd d| + 4 * r / Real.sqrt ((s : ℝ) + 1)) * hn Y) :=
          mul_le_mul_of_nonneg_left (Tc_Ac_le hs hr hY) (pow_nonneg hk _)
      _ = _ := by ring

/-- The current under `𝒯_I^n`, `I` = all `r` sites, when `|c_d| + 4r/√(s+1) ≤ ρ_d`. -/
theorem nrmA_Tc_xcur (hs : 2 ≤ s) (hr : 2 * r < s)
    (hρ : |cd d| + 4 * r / Real.sqrt ((s : ℝ) + 1) ≤ rho d)
    {q : Matrix (Fin d) (Fin d) ℂ} (hqH : qᴴ = q) (hq0 : q ≠ 0) (hqt : trace q = 0)
    {y y' : Fin r} (hyy : y ≠ y') (n : ℕ) :
    nrmA ((Tc (s := s) univ)^[n] (xcur q y y')) ≤ Real.sqrt 2 * rho d ^ n := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have h := Tc_iter_Ac_le hs hr n (xcur_mem_Ac (s := s) hqt y y')
  have hk : 0 ≤ |cd d| + 4 * r / Real.sqrt ((s : ℝ) + 1) := by positivity
  have hp : (|cd d| + 4 * r / Real.sqrt ((s : ℝ) + 1)) ^ n ≤ rho d ^ n := pow_le_pow_left₀ hk hρ n
  have hx := nrmA_xcur (r := r) hqH hq0 hqt hyy
  rw [nrmA_eq] at hx ⊢
  have hpos : 0 < Real.sqrt ((d : ℝ) ^ r) := Real.sqrt_pos.mpr (pow_pos hd0 r)
  rw [div_le_iff₀ hpos]
  have hxn : hn (xcur q y y') = Real.sqrt 2 * Real.sqrt ((d : ℝ) ^ r) := by
    rw [div_eq_iff hpos.ne'] at hx; exact hx
  calc hn ((Tc (s := s) univ)^[n] (xcur q y y'))
      ≤ (|cd d| + 4 * r / Real.sqrt ((s : ℝ) + 1)) ^ n * hn (xcur q y y') := h
    _ ≤ rho d ^ n * hn (xcur q y y') := mul_le_mul_of_nonneg_right hp (hn_nonneg _)
    _ = Real.sqrt 2 * rho d ^ n * Real.sqrt ((d : ℝ) ^ r) := by rw [hxn]; ring

end Adj

/-! ### prop:one-row: `I = [-1, 1]` -/

/-- `s₀(d) = ⌈(24/(1-|c_d|))²⌉`. -/
def s0 (d : ℕ) : ℕ := ⌈(24 / (1 - |cd d|)) ^ 2⌉₊

lemma s0_spec (hd : 2 ≤ d) {s : ℕ} (hs : s0 d ≤ s) :
    7 ≤ s ∧ |cd d| + 4 * (3 : ℕ) / Real.sqrt ((s : ℝ) + 1) ≤ rho d := by
  have hc := Kpz.abs_cd_lt_one d hd
  set δ := 1 - |cd d| with hδ
  have hδ0 : 0 < δ := by linarith
  have hδ1 : δ ≤ 1 := by linarith [abs_nonneg (cd d)]
  have h1 : (24 / δ) ^ 2 ≤ (s : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hs)
  have h24 : 24 ≤ 24 / δ := by rw [le_div_iff₀ hδ0]; linarith
  have h576 : (576 : ℝ) ≤ s := by nlinarith
  refine ⟨by exact_mod_cast (show (7 : ℝ) ≤ s by linarith), ?_⟩
  have hsq : 24 / δ ≤ Real.sqrt ((s : ℝ) + 1) := by
    rw [show 24 / δ = Real.sqrt ((24 / δ) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have hpos : 0 < Real.sqrt ((s : ℝ) + 1) := lt_of_lt_of_le (by positivity) hsq
  have h12 : 4 * ((3 : ℕ) : ℝ) / Real.sqrt ((s : ℝ) + 1) ≤ δ / 2 := by
    rw [div_le_iff₀ hpos]
    have := mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ δ / 2)
    have e : δ / 2 * (24 / δ) = 12 := by field_simp <;> ring
    push_cast
    linarith
  unfold rho
  rw [← hδ] at *
  linarith

/-- **Finite input of prop:one-row**: on `I = [-1, 1]` (Lean sites `0, 1, 2`), for
`s ≥ s₀(d)`, any bond `{y, y+1} ⊂ I` (`m ∈ {-1, 0}`) and any `O`,
`|⟨O, 𝒯_I^n S^y x⟩| ≤ √2 ρ_d^n nrm O` (`≤ 2 ρ_d^n nrm O`). -/
theorem one_row_input (hd : 2 ≤ d) {s : ℕ} (hs : s0 d ≤ s)
    {q : Matrix (Fin d) (Fin d) ℂ} (hqH : qᴴ = q) (hq0 : q ≠ 0) (hqt : trace q = 0)
    (O : Matrix (Cfg d 3) (Cfg d 3) ℂ) (y : Fin 3) (hy : y.val + 1 < 3) (n : ℕ) :
    ‖((d : ℂ) ^ 3)⁻¹ * trace (Oᴴ * (Tc (s := s) univ)^[n] (xcur q y ⟨y.val + 1, hy⟩))‖
      ≤ Real.sqrt 2 * rho d ^ n * nrmA O := by
  obtain ⟨h7, hρ⟩ := s0_spec hd hs
  have hyy : y ≠ ⟨y.val + 1, hy⟩ := fun e => by have := congrArg Fin.val e; simp at this
  have h := nrmA_Tc_xcur (r := 3) (by omega) (by omega) hρ hqH hq0 hqt hyy n
  calc _ ≤ nrmA O * nrmA ((Tc (s := s) univ)^[n] (xcur q y ⟨y.val + 1, hy⟩)) := pair_le _ _
    _ ≤ nrmA O * (Real.sqrt 2 * rho d ^ n) := by
        unfold nrmA at h ⊢; exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
    _ = _ := by ring

/-! ### cor:mixed: `I = [-R₀+1, 1]`, bonds `{-1, 0}` and `{0, 1}` -/

/-- The coefficient `a_{-1} = ⟨O, 𝒯_I^n S^{-1} x⟩` on `I` = Lean sites `0, …, R + 1`
(manuscript `[-R₀+1, 1]`), current on the bond `{R-1, R}` (manuscript `{-1, 0}`); `R ≥ 1`. -/
def colCoefM1 (s n R : ℕ) (q : Matrix (Fin d) (Fin d) ℂ)
    (O : Matrix (Cfg d (R + 1)) (Cfg d (R + 1)) ℂ) : ℂ :=
  ((d : ℂ) ^ (R + 1 + 1))⁻¹ * trace ((padR 1 O)ᴴ * (Tc (s := s) univ)^[n]
      (xcur q (⟨R - 1, by omega⟩ : Fin (R + 1 + 1)) ⟨R, by omega⟩))

/-- **Finite input of cor:mixed** for `m ∈ {-1, 0}`: under the hypotheses of prop:block for
`r = R₀ + 1 = R + 2`, `|a_m| ≤ nrm O (√2 ρ_d^n + √2 C_blk √r λ^{J/2})`. -/
theorem mixed_coef_le (hd : 2 ≤ d) {s J R : ℕ} (hJ : 2 ≤ J) (hR : 1 ≤ R)
    (hlam : lamB d (R + 2) s J ≤ eps0B d)
    (hJs : ((J : ℝ) + 1) / Real.sqrt ((s : ℝ) + 1) ≤ eps0B d)
    {q : Matrix (Fin d) (Fin d) ℂ} (hqH : qᴴ = q) (hq0 : q ≠ 0) (hqt : trace q = 0)
    (O : Matrix (Cfg d (R + 1)) (Cfg d (R + 1)) ℂ) (n : ℕ) :
    ‖colCoefM1 s n R q O‖ ≤ nrmA O * (Real.sqrt 2 * rho d ^ n
        + Real.sqrt 2 * CblkB d * Real.sqrt ((R + 2 : ℕ) : ℝ) * lamB d (R + 2) s J ^ ((J : ℝ) / 2))
    ∧ ‖colCoef s n R q O 0‖ ≤ nrmA O * (Real.sqrt 2 * rho d ^ n
        + Real.sqrt 2 * CblkB d * Real.sqrt ((R + 2 : ℕ) : ℝ) * lamB d (R + 2) s J ^ ((J : ℝ) / 2)) := by
  constructor
  · have hb := prop_block (r := R + 1 + 1) (s := s) hd hJ (by omega) hlam hJs hqH hq0 hqt
      (⟨R - 1, by omega⟩ : Fin (R + 1 + 1)) (by simp) n
    have e : (⟨(⟨R - 1, by omega⟩ : Fin (R + 1 + 1)).val + 1, by simp⟩ : Fin (R + 1 + 1))
        = ⟨R, by omega⟩ := by ext; simp; omega
    rw [e] at hb
    unfold colCoefM1
    refine (pair_le _ _).trans ?_
    rw [nrmA_padR]
    exact mul_le_mul_of_nonneg_left hb (by unfold nrmA; exact Real.sqrt_nonneg _)
  · have hb := prop_block (r := R + 1 + (0 + 1)) (s := s) hd hJ (by omega) hlam hJs hqH hq0 hqt
      (⟨R + 0, by omega⟩ : Fin (R + 1 + (0 + 1))) (by simp) n
    unfold colCoef
    refine (pair_le _ _).trans ?_
    rw [nrmA_padR]
    exact mul_le_mul_of_nonneg_left hb (by unfold nrmA; exact Real.sqrt_nonneg _)

/-- **Finite form of cor:mixed**: the two near coefficients and the colligation series together,
`|a_{-1}| + |a_0| + |Σ_{m≥1} a_m ζ^m| ≤ nrm O (2√2 ρ_d^n + 2√2 C_blk √r λ^{J/2} + 2√(2R) α_n)`
for `|ζ| < 1` (`r = R₀ + 1`, `R = R₀ - 1`; the manuscript's constant `C` absorbs the `2√2`). -/
theorem mixed_input (hd : 2 ≤ d) {s J R : ℕ} (hJ : 2 ≤ J) (hR : 1 ≤ R)
    (hlam : lamB d (R + 2) s J ≤ eps0B d)
    (hJs : ((J : ℝ) + 1) / Real.sqrt ((s : ℝ) + 1) ≤ eps0B d)
    {q : Matrix (Fin d) (Fin d) ℂ} (hqH : qᴴ = q) (hq0 : q ≠ 0) (hqt : trace q = 0)
    (O : Matrix (Cfg d (R + 1)) (Cfg d (R + 1)) ℂ) (hO : (siteMU (Fin.last R)).ptr O = 0)
    (hO1 : ptrLeft O R = 0) (n : ℕ) {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    ∃ g : ℂ, HasSum (fun m : ℕ => colCoef s n R q O (m + 1) * ζ ^ (m + 1)) g ∧
      ‖colCoefM1 s n R q O‖ + ‖colCoef s n R q O 0‖ + ‖g‖
        ≤ nrmA O * (2 * Real.sqrt 2 * rho d ^ n
          + 2 * Real.sqrt 2 * CblkB d * Real.sqrt ((R + 2 : ℕ) : ℝ)
            * lamB d (R + 2) s J ^ ((J : ℝ) / 2)
          + 2 * Real.sqrt (2 * R) * Kpz.alpha d s n) := by
  obtain ⟨g, hg, hgb⟩ := column hd hqH hq0 hqt s n R O hO hO1 hζ
  obtain ⟨h1, h2⟩ := mixed_coef_le hd hJ hR hlam hJs hqH hq0 hqt O n
  refine ⟨g, hg, ?_⟩
  nlinarith [h1, h2, hgb]

end Kpz.CurrentBound
