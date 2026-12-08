import Kpz.Singlet.EnergyAnchored
import Kpz.Singlet.HiddenTransfer
import Kpz.Singlet.Overlap

/-!
# The lower bound of thm:hidden

For `d ≥ 3`, `d_B ≥ 4v²/(d²-1)` and `𝒟 ≥ 2/(d²-1)` (`le_dB`, `le_diffCoef`).

* Spectral inequalities for a bounded self-adjoint `A` with spectral measures `μ_x`
  (`Kpz.Inputs.SpecRes` of `s ↦ e^{isA}`): `|⟨x, Ax⟩| ≤ ∫ |w| dμ_x` (`norm_inner_self_le`),
  the parallelogram law `μ_{x+y} + μ_{x-y} = 2μ_x + 2μ_y`, and hence the Cauchy–Schwarz
  inequality of the proof of thm:hidden in the form
  `2 Re⟨x, Ay⟩ ≤ s ∫ |w| dμ_x + s⁻¹ ∫ |w| dμ_y` for every `s > 0` (`two_re_inner_le`);
  `∫ |w| dμ_x ≤ ‖x‖ ‖Ax‖` (`integral_abs_sm_le`).
* lem:overlap, first formula, on the infinite chain (`inner_adB_dvec_enV`): for a real diagonal
  `B` in a frame containing the sites `j - 1, j, j + 1`,
  `⟨i[e_j, B], 𝓔_{j-1}⟩ = 2τ(Be_j) - dτ(B(e_{j-1}e_j + e_je_{j-1}))`, where
  `τ(Be_j) = E[B 1{w_j = w_{j+1}}]` and `τ(Be_{j-1}e_j) = τ(Be_je_{j-1}) =
  E[B 1{w_{j-1} = w_j = w_{j+1}}]`.
* lem:overlap on the infinite chain for every vector `B` of `ℋ` (`inner_adB_enV_left`,
  `inner_adB_enV_right`), from the antisymmetry `⟨i[e_j, B], Z⟩ = ⟨B, -i[e_j, Z]⟩` and the
  Temperley–Lieb identities for `[e_j, [e_{j-1}, e_j]]` and `[e_j, [e_j, e_{j+1}]]`; the vanishing
  for disjoint supports and every `B` (`inner_adB_enV_far`), for real diagonal local `B`
  (`inner_adB_dvec_enV_eq_zero`) and for limits of these in `ℋ`
  (`inner_adB_enV_eq_zero_of_tendsto`).
* The overlap of the hidden current with the energy current (`inner_jHid_enV`):
  `τ(j^σ_0 𝓔_{-1}) = -4v/d`. It is computed with `B = σ_1`, for which `i[e_0, B] = j^σ_0`
  by definition, through the local approximants `σ^{(r)}_1`: `τ(σ^{(r)}_1 e_{-1}e_0) = v/d²`
  exactly (on `{w_{-1} = w_0}` the steps `-1, 0` backtrack), and `τ(σ^{(r)}_1 e_0) = -v/d` up to
  the probability that the walk of the past is within distance one of the root.
* Hence `⟨V_E a, Ẽ⟩ = -⟨ĵ, Ẽ⟩ = 4v/d` (`inner_VE_aK_enK`, by eq:VE and `Ẽ ∈ Ran P`), and with
  `‖Ẽ‖² = 2(1 - d⁻²)`, `‖V_E Ẽ‖ ≤ ‖2ẽ - C̃‖ = √(8(1 - d⁻²))` the lower bound follows.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

open Filter Topology MeasureTheory Kpz.Setting Kpz.Rows Kpz.Fibre Matrix
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace Kpz.Singlet

/-! ### Spectral inequalities -/

section Spectral

open Kpz.Inputs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A : E →L[ℂ] E} {P : Set ℝ → E →L[ℂ] E}

/-- `∫ w² dμ_x ≤ ‖Ax‖²`. -/
lemma integral_sq_sm_le (hA : IsSelfAdjoint A) (hS : SpecRes (expOp A) P) (x : E) :
    Integrable (fun w : ℝ => w ^ 2) (hS.sm x) ∧ ∫ w, w ^ 2 ∂(hS.sm x) ≤ ‖A x‖ ^ 2 :=
  integral_sq_le_of_norm_sub_le hS (uGroup_expOp hA) fun s =>
    IsGen.norm_sub_le (uGroup_expOp hA) (isGen_expOp A x) s

lemma integrable_abs_sm (hA : IsSelfAdjoint A) (hS : SpecRes (expOp A) P) (x : E) :
    Integrable (fun w : ℝ => |w|) (hS.sm x) := by
  refine ((((integral_sq_sm_le hA hS x).1).add (integrable_const 1)).div_const 2).mono'
    continuous_abs.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_abs]
  show |w| ≤ (w ^ 2 + 1) / 2
  nlinarith [sq_nonneg (|w| - 1), sq_abs w]

/-- `|⟨x, Ax⟩| ≤ ∫ |w| dμ_x`: the difference quotients of `s ↦ ⟨x, e^{isA}x⟩ = ∫ e^{isw} dμ_x`
at `0` are bounded by `∫ |w| dμ_x` because `|e^{iθ} - 1| ≤ |θ|`. -/
theorem norm_inner_self_le (hA : IsSelfAdjoint A) (hS : SpecRes (expOp A) P) (x : E) :
    ‖⟪x, A x⟫_ℂ‖ ≤ ∫ w, |w| ∂(hS.sm x) := by
  set μ := hS.sm x
  have hT := (isGen_expOp A x).tendsto_slope_zero
  have hT2 := Filter.Tendsto.inner (𝕜 := ℂ) (tendsto_const_nhds (x := x)) hT
  have hb : ∀ t : ℝ, t ≠ 0 →
      ‖⟪x, t⁻¹ • (expOp A (0 + t) x - expOp A 0 x)⟫_ℂ‖ ≤ ∫ w, |w| ∂μ := by
    intro t ht
    have e1 : ⟪x, x⟫_ℂ = ∫ _w, (1 : ℂ) ∂μ := by
      rw [integral_const, Complex.real_smul, mul_one, hS.sm_real_univ x,
        inner_self_eq_norm_sq_to_K]
      push_cast; rfl
    rw [zero_add, expOp_zero, ContinuousLinearMap.one_apply, ← Complex.coe_smul,
      inner_smul_right, inner_sub_right, ← hS.charFun_sm, e1, charFun_apply_real,
      ← integral_sub (integrable_cexp μ t) (integrable_const _), norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_inv]
    have hb : ‖∫ w, (Complex.exp (t * w * Complex.I) - 1) ∂μ‖ ≤ ∫ w, |t| * |w| ∂μ := by
      refine norm_integral_le_of_norm_le ((integrable_abs_sm hA hS x).const_mul _)
        (Eventually.of_forall fun w => ?_)
      have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t * w)
      rw [Real.norm_eq_abs, abs_mul] at this
      convert this using 3
      push_cast; ring_nf
    rw [integral_const_mul] at hb
    have ht' : 0 < |t| := abs_pos.2 ht
    calc |t|⁻¹ * ‖∫ w, (Complex.exp (t * w * Complex.I) - 1) ∂μ‖
        ≤ |t|⁻¹ * (|t| * ∫ w, |w| ∂μ) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = ∫ w, |w| ∂μ := by field_simp
  have := le_of_tendsto hT2.norm (eventually_nhdsWithin_of_forall hb)
  rwa [inner_smul_right, norm_mul, Complex.norm_I, one_mul] at this

/-- The parallelogram law for spectral measures: `μ_{x+y} + μ_{x-y} = 2(μ_x + μ_y)`. -/
lemma sm_add_add_sm_sub {V : ℝ → E →L[ℂ] E} (hS : SpecRes V P) (x y : E) :
    hS.sm (x + y) + hS.sm (x - y) = (2 : ℝ≥0∞) • (hS.sm x + hS.sm y) := by
  refine Measure.ext fun B hB => ?_
  rw [Measure.add_apply, Measure.smul_apply, Measure.add_apply, hS.sm_apply _ hB,
    hS.sm_apply _ hB, hS.sm_apply _ hB, hS.sm_apply _ hB, map_add, map_sub, smul_eq_mul,
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
    parallelogram_law_with_norm ℂ]

/-- `μ_{tx} = t² μ_x` for real `t`. -/
lemma sm_smul {V : ℝ → E →L[ℂ] E} (hS : SpecRes V P) (t : ℝ) (x : E) :
    hS.sm ((t : ℂ) • x) = ENNReal.ofReal (t ^ 2) • hS.sm x := by
  refine Measure.ext fun B hB => ?_
  rw [Measure.smul_apply, hS.sm_apply _ hB, hS.sm_apply _ hB, map_smul, norm_smul, smul_eq_mul,
    ← ENNReal.ofReal_mul (sq_nonneg _), Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

lemma integral_abs_sm_add (hA : IsSelfAdjoint A) (hS : SpecRes (expOp A) P) (x y : E) :
    ∫ w, |w| ∂(hS.sm (x + y)) + ∫ w, |w| ∂(hS.sm (x - y)) =
      2 * (∫ w, |w| ∂(hS.sm x) + ∫ w, |w| ∂(hS.sm y)) := by
  rw [← integral_add_measure (integrable_abs_sm hA hS _) (integrable_abs_sm hA hS _),
    sm_add_add_sm_sub, integral_smul_measure,
    integral_add_measure (integrable_abs_sm hA hS _) (integrable_abs_sm hA hS _)]
  simp

lemma integral_abs_sm_smul (hS : SpecRes (expOp A) P) (t : ℝ) (x : E) :
    ∫ w, |w| ∂(hS.sm ((t : ℂ) • x)) = t ^ 2 * ∫ w, |w| ∂(hS.sm x) := by
  rw [sm_smul, integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]

/-- `|Re⟨x, Ax⟩| ≤ ∫ |w| dμ_x`. -/
lemma abs_re_inner_self_le (hA : IsSelfAdjoint A) (hS : SpecRes (expOp A) P) (x : E) :
    |(⟪x, A x⟫_ℂ).re| ≤ ∫ w, |w| ∂(hS.sm x) :=
  (Complex.abs_re_le_norm _).trans (norm_inner_self_le hA hS x)

/-- `4 Re⟨x, Ay⟩ ≤ 2 ∫ |w| dμ_x + 2 ∫ |w| dμ_y`. -/
lemma four_re_inner_le (hA : IsSelfAdjoint A) (hS : SpecRes (expOp A) P) (x y : E) :
    4 * (⟪x, A y⟫_ℂ).re ≤ 2 * (∫ w, |w| ∂(hS.sm x) + ∫ w, |w| ∂(hS.sm y)) := by
  have h1 := abs_re_inner_self_le hA hS (x + y)
  have h2 := abs_re_inner_self_le hA hS (x - y)
  have hs : ⟪y, A x⟫_ℂ = conj ⟪x, A y⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, hA.adjoint_eq, inner_conj_symm]
  have e : (⟪x + y, A (x + y)⟫_ℂ).re - (⟪x - y, A (x - y)⟫_ℂ).re = 4 * (⟪x, A y⟫_ℂ).re := by
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, Complex.add_re, Complex.sub_re, hs, Complex.conj_re]
    ring
  rw [← integral_abs_sm_add hA hS, ← e]
  have := abs_le.1 h1
  have := abs_le.1 h2
  linarith

/-- The Cauchy–Schwarz step of thm:hidden: `2 Re⟨x, Ay⟩ ≤ s ∫ |w| dμ_x + s⁻¹ ∫ |w| dμ_y` for every
`s > 0` (so `(Re⟨x, Ay⟩)² ≤ ⟨x, |A|x⟩⟨y, |A|y⟩`). -/
theorem two_re_inner_le (hA : IsSelfAdjoint A) (hS : SpecRes (expOp A) P) (x y : E) {s : ℝ}
    (hs : 0 < s) :
    2 * (⟪x, A y⟫_ℂ).re ≤ s * ∫ w, |w| ∂(hS.sm x) + s⁻¹ * ∫ w, |w| ∂(hS.sm y) := by
  set t := Real.sqrt s with ht
  have ht0 : 0 < t := Real.sqrt_pos.2 hs
  have ht2 : t ^ 2 = s := Real.sq_sqrt hs.le
  have h := four_re_inner_le hA hS ((t : ℂ) • x) (((t⁻¹ : ℝ) : ℂ) • y)
  rw [integral_abs_sm_smul, integral_abs_sm_smul, map_smul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ht0.ne',
    Complex.ofReal_one, one_mul, inv_pow, ht2] at h
  linarith

/-- `∫ |w| dμ_x ≤ (λC² + λ⁻¹‖x‖²)/2` for `‖Ax‖ ≤ C` and `λ > 0`. -/
theorem integral_abs_sm_le (hA : IsSelfAdjoint A) (hS : SpecRes (expOp A) P) (x : E) {C : ℝ}
    (hC : ‖A x‖ ≤ C) {l : ℝ} (hl : 0 < l) :
    ∫ w, |w| ∂(hS.sm x) ≤ (l * C ^ 2 + l⁻¹ * ‖x‖ ^ 2) / 2 := by
  obtain ⟨hi2, h2⟩ := integral_sq_sm_le hA hS x
  have hpt : ∀ w : ℝ, |w| ≤ (l * w ^ 2 + l⁻¹) / 2 := by
    intro w
    have h0 : 0 ≤ (l * |w| - 1) ^ 2 := sq_nonneg _
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have e : l * w ^ 2 + l⁻¹ = l⁻¹ * ((l * |w|) ^ 2 + 1) := by
      rw [mul_pow, sq_abs]; field_simp
    rw [e]
    have : 2 * (l * |w|) ≤ (l * |w|) ^ 2 + 1 := by nlinarith
    calc |w| * 2 = l⁻¹ * (2 * (l * |w|)) := by field_simp
      _ ≤ l⁻¹ * ((l * |w|) ^ 2 + 1) := mul_le_mul_of_nonneg_left this (by positivity)
  have hR : Integrable (fun w : ℝ => (l * w ^ 2 + l⁻¹) / 2) (hS.sm x) :=
    ((hi2.const_mul l).add (integrable_const l⁻¹)).div_const 2
  have hint := integral_mono (integrable_abs_sm hA hS x) hR hpt
  rw [integral_div, integral_add (hi2.const_mul l) (integrable_const _), integral_const_mul,
    integral_const, smul_eq_mul, hS.sm_real_univ] at hint
  refine hint.trans ?_
  have hC2 : ‖A x‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hC 2
  have := mul_le_mul_of_nonneg_left (h2.trans hC2) hl.le
  rw [mul_comm (‖x‖ ^ 2) l⁻¹]
  linarith

end Spectral

/-! ### lem:overlap on the infinite chain -/

section Overlap

variable {d : ℕ} [NeZero d]

attribute [local instance 100] LieRing.ofAssociativeRing

lemma trace_diagonal_mul_ite {L : ℕ} (g : Config d L → ℝ) (c : Config d L → Prop)
    [DecidablePred c] (X : Op d L) (hX : ∀ w, X w w = if c w then 1 else 0) :
    trace (diagonal (fun u => ((g u : ℝ) : ℂ)) * X) =
      (((d : ℝ) ^ L * avg (fun u => if c u then g u else 0) : ℝ) : ℂ) := by
  rw [trace_diagonal_mul, ← sum_eq_pow_mul_avg _ (Nat.pos_of_ne_zero (NeZero.ne d)),
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [hX]; split_ifs <;> simp

/-- **lem:overlap, first formula, on the infinite chain**: for a real diagonal `B` in a frame
`[a, a + L)` containing the sites `j - 1, j, j + 1` (`j = a + m + 1`),
`⟨i[e_j, B], 𝓔_{j-1}⟩ = 2τ(Be_j) - dτ(B(e_{j-1}e_j + e_je_{j-1}))
= 2E[B 1{w_j = w_{j+1}}] - 2dE[B 1{w_{j-1} = w_j = w_{j+1}}]`. -/
theorem inner_adB_dvec_enV (f : ICfg d → ℝ) {a x l : ℤ} {L m : ℕ} (hx : x = a + (m + 1 : ℕ))
    (hl : l = a + m) (hm : m + 2 < L) :
    ⟪Complex.I • adB (tlB d) x (dvec f a L), enV l⟫_ℂ =
      ((2 * avg (fun u : Config d L =>
          if u ⟨m + 1, by omega⟩ = u ⟨m + 2, hm⟩ then f (ex a L u) else 0) -
        2 * d * avg (fun u : Config d L =>
          if u ⟨m, by omega⟩ = u ⟨m + 1, by omega⟩ ∧ u ⟨m + 1, by omega⟩ = u ⟨m + 2, hm⟩
            then f (ex a L u) else 0) : ℝ) : ℂ) := by
  set D : Op d L := diagonal fun u => ((f (ex a L u) : ℝ) : ℂ) with hD
  have h1 : dvec f a L = Setting.emb a L D := rfl
  rw [h1, adB_frame (b := a) (m := m + 1) hx (by omega) D,
    enV_frame (b := a) (L := L) (m := m) hl (by omega), ← Setting.emb_smul, inner_emb]
  have hH : (Complex.I • ⁅(bond (m + 1) : Op d L), D⁆)ᴴ =
      Complex.I • ⁅(bond (m + 1) : Op d L), D⁆ := by
    have hDs : Dᴴ = D := by
      rw [hD, diagonal_conjTranspose]
      congr 1
    rw [conjTranspose_smul, Ring.lie_def, conjTranspose_sub, conjTranspose_mul,
      conjTranspose_mul, bond_conjTranspose, hDs, Complex.star_def, Complex.conj_I, neg_smul,
      ← smul_neg, neg_sub]
  have e1 := trace_diagonal_mul_ite (fun u => f (ex a L u))
    (fun u : Config d L => u ⟨m + 1, by omega⟩ = u ⟨m + 2, hm⟩) (bond (m + 1))
    (fun w => bond_apply_self (l := m + 1) (by omega) w)
  have e2 := trace_diagonal_mul_ite (fun u => f (ex a L u))
    (fun u : Config d L =>
      u ⟨m, by omega⟩ = u ⟨m + 1, by omega⟩ ∧ u ⟨m + 1, by omega⟩ = u ⟨m + 2, hm⟩)
    ((bond m : Op d L) * bond (m + 1)) (fun w => bond_mul_succ_apply_self (by omega) w)
  have e3 := trace_diagonal_mul_ite (fun u => f (ex a L u))
    (fun u : Config d L =>
      u ⟨m, by omega⟩ = u ⟨m + 1, by omega⟩ ∧ u ⟨m + 1, by omega⟩ = u ⟨m + 2, hm⟩)
    ((bond (m + 1) : Op d L) * bond m) (fun w => bond_succ_mul_apply_self (by omega) w)
  rw [hH, overlap_left (by omega), e1, Matrix.mul_add, trace_add, e2, e3]
  have hd : ((d : ℂ) ^ L) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne d))
  push_cast
  field_simp
  ring

/-! ### lem:overlap on the infinite chain, for every vector -/

/-- `i[e_x, ·]` is antisymmetric: `⟨i[e_x, B], Z⟩ = ⟨B, -i[e_x, Z]⟩`. -/
lemma inner_I_adB (x : ℤ) (B Z : Hs d) :
    ⟪Complex.I • adB (tlB d) x B, Z⟫_ℂ = ⟪B, (-Complex.I) • adB (tlB d) x Z⟫_ℂ := by
  rw [inner_smul_left, adB_symm, inner_smul_right, Complex.conj_I]

/-- `[e, [p, e]] = 2e - d(pe + ep)` for `p = e_m`, `e = e_{m+1}`. -/
lemma lie_bond_succ_cm {L m : ℕ} (hm : m + 2 < L) :
    ⁅(bond (m + 1) : Op d L), (cm m : Op d L)⁆ =
      (2 : ℂ) • (bond (m + 1) : Op d L) -
        (d : ℂ) • ((bond m : Op d L) * bond (m + 1) + bond (m + 1) * bond m) := by
  set p : Op d L := bond m
  set e : Op d L := bond (m + 1)
  have hee : e * e = (d : ℂ) • e := bond_mul_self (m + 1)
  have hepe : e * p * e = e := bond_succ_mul_mul hm
  have h1 : ⁅e, (cm m : Op d L)⁆ = e * p * e + e * p * e - (e * e) * p - p * (e * e) := by
    unfold cm; rw [Ring.lie_def, Ring.lie_def]; noncomm_ring
  rw [h1, hepe, hee, Matrix.smul_mul, Matrix.mul_smul]
  module

/-- `[e, [e, r]] = d(er + re) - 2e` for `e = e_m`, `r = e_{m+1}`. -/
lemma lie_bond_cm_self {L m : ℕ} (hm : m + 2 < L) :
    ⁅(bond m : Op d L), (cm m : Op d L)⁆ =
      (d : ℂ) • ((bond m : Op d L) * bond (m + 1) + bond (m + 1) * bond m) -
        (2 : ℂ) • (bond m : Op d L) := by
  set e : Op d L := bond m
  set r : Op d L := bond (m + 1)
  have hee : e * e = (d : ℂ) • e := bond_mul_self m
  have here : e * r * e = e := bond_mul_succ_mul hm
  have h1 : ⁅e, (cm m : Op d L)⁆ = (e * e) * r + r * (e * e) - e * r * e - e * r * e := by
    unfold cm; rw [Ring.lie_def, Ring.lie_def]; noncomm_ring
  rw [h1, here, hee, Matrix.smul_mul, Matrix.mul_smul]
  module

/-- **lem:overlap, first formula, on the infinite chain, for every vector `B`**: in a frame
`[b, b + L)` containing the sites `j - 1, j, j + 1` (`j = b + m + 1`),
`⟨i[e_j, B], 𝓔_{j-1}⟩ = 2⟨B, e_j⟩ - d⟨B, e_{j-1}e_j + e_je_{j-1}⟩`. For `B` the vector of a local
self-adjoint operator this is `τ(J_B 𝓔_{j-1}) = 2τ(Be_j) - dτ(B(e_{j-1}e_j + e_je_{j-1}))`; both
sides are continuous in `B`, so no locality or bound on `B` is needed. -/
theorem inner_adB_enV_left (B : Hs d) {b x : ℤ} {L m : ℕ} (hx : x = b + (m + 1 : ℕ))
    (hm : m + 2 < L) :
    ⟪Complex.I • adB (tlB d) x B, enV (x - 1)⟫_ℂ =
      2 * ⟪B, bondVec x⟫_ℂ - (d : ℂ) *
        ⟪B, Setting.emb b L ((bond m : Op d L) * bond (m + 1) + bond (m + 1) * bond m)⟫_ℂ := by
  rw [inner_I_adB, enV_frame (b := b) (L := L) (m := m) (by push_cast at hx; omega) hm,
    adB_frame (b := b) (L := L) (m := m + 1) hx (by omega), ← Setting.emb_smul, lie_smul,
    smul_smul, show -Complex.I * Complex.I = 1 by rw [neg_mul, Complex.I_mul_I, neg_neg],
    one_smul, lie_bond_succ_cm hm, sub_eq_add_neg, Setting.emb_add, ← neg_smul,
    Setting.emb_smul, Setting.emb_smul, inner_add_right, inner_smul_right, inner_smul_right,
    bondVec_frame (b := b) (L := L) (m := m + 1) hx (by omega)]
  ring

/-- **lem:overlap, second formula, on the infinite chain, for every vector `B`**: in a frame
`[b, b + L)` containing the sites `j, j + 1, j + 2` (`j = b + m`),
`⟨i[e_j, B], 𝓔_j⟩ = d⟨B, e_je_{j+1} + e_{j+1}e_j⟩ - 2⟨B, e_j⟩`. -/
theorem inner_adB_enV_right (B : Hs d) {b x : ℤ} {L m : ℕ} (hx : x = b + m) (hm : m + 2 < L) :
    ⟪Complex.I • adB (tlB d) x B, enV x⟫_ℂ =
      (d : ℂ) * ⟪B, Setting.emb b L ((bond m : Op d L) * bond (m + 1) + bond (m + 1) * bond m)⟫_ℂ -
        2 * ⟪B, bondVec x⟫_ℂ := by
  rw [inner_I_adB, enV_frame (b := b) (L := L) (m := m) hx hm,
    adB_frame (b := b) (L := L) (m := m) hx (by omega), ← Setting.emb_smul, lie_smul,
    smul_smul, show -Complex.I * Complex.I = 1 by rw [neg_mul, Complex.I_mul_I, neg_neg],
    one_smul, lie_bond_cm_self hm, sub_eq_add_neg, Setting.emb_add, ← neg_smul,
    Setting.emb_smul, Setting.emb_smul, inner_add_right, inner_smul_right, inner_smul_right,
    bondVec_frame (b := b) (L := L) (m := m) hx (by omega)]
  ring

/-- **lem:overlap, vanishing away from the bond, for every vector `B`**: if the supports
`{l, l+1, l+2}` of `𝓔_l` and `{j, j+1}` of `e_j` are disjoint, `⟨i[e_j, B], 𝓔_l⟩ = 0`. -/
theorem inner_adB_enV_far (B : Hs d) {x l : ℤ} (h : x + 1 < l ∨ l + 2 < x) :
    ⟪Complex.I • adB (tlB d) x B, enV l⟫_ℂ = 0 := by
  have hmem : enV (d := d) l ∈ HL (Iv l 3) := by
    rw [enV_frame (b := l) (L := 3) (m := 0) (by simp) (by omega)]
    exact Setting.emb_mem _ _
  rw [inner_I_adB, adB_eq_zero (tlB d) hmem (by simp only [Iv, Set.mem_setOf_eq]; omega)
    (by simp only [Iv, Set.mem_setOf_eq]; omega), smul_zero, inner_zero_right]

/-- **lem:overlap, vanishing, on the infinite chain**: for a real diagonal `B` depending on the
letters in `[a, a + r)`, `⟨i[e_j, B], 𝓔_l⟩ = 0` for `l ∉ {j - 1, j}`. -/
theorem inner_adB_dvec_enV_eq_zero {f : ICfg d → ℝ} {a : ℤ} {r : ℕ} (hf : DepOn f a r)
    {x l : ℤ} (h1 : l ≠ x - 1) (h2 : l ≠ x) :
    ⟪Complex.I • adB (tlB d) x (dvec f a r), enV l⟫_ℂ = 0 := by
  set b : ℤ := min a (min x l) with hb
  set L : ℕ := (max (a + r) (max (x + 2) (l + 3)) - b).toNat with hL
  have hbx : b ≤ x := le_trans (min_le_right _ _) (min_le_left _ _)
  have hbl : b ≤ l := le_trans (min_le_right _ _) (min_le_right _ _)
  have hba : b ≤ a := min_le_left _ _
  have hxL : x + 2 ≤ b + L := by
    have := le_max_left (x + 2) (l + 3)
    have := le_max_right (a + r) (max (x + 2) (l + 3)); omega
  have hlL : l + 3 ≤ b + L := by
    have := le_max_right (x + 2) (l + 3)
    have := le_max_right (a + r) (max (x + 2) (l + 3)); omega
  have haL : a + r ≤ b + L := by
    have := le_max_left (a + r) (max (x + 2) (l + 3)); omega
  set mx : ℕ := (x - b).toNat with hmx
  set ml : ℕ := (l - b).toNat with hml
  have hxb : x = b + mx := by omega
  have hlb : l = b + ml := by omega
  rw [dvec_frame hf hba haL]
  set D : Op d L := diagonal fun u => ((f (ex b L u) : ℝ) : ℂ) with hD
  have h0 : dvec f b L = Setting.emb b L D := rfl
  rw [h0, adB_frame (b := b) (L := L) (m := mx) hxb (by omega) D,
    enV_frame (b := b) (L := L) (m := ml) hlb (by omega), ← Setting.emb_smul, inner_emb]
  have hH : (Complex.I • ⁅(bond mx : Op d L), D⁆)ᴴ = Complex.I • ⁅(bond mx : Op d L), D⁆ := by
    have hDs : Dᴴ = D := by
      rw [hD, diagonal_conjTranspose]
      congr 1
    rw [conjTranspose_smul, Ring.lie_def, conjTranspose_sub, conjTranspose_mul,
      conjTranspose_mul, bond_conjTranspose, hDs, Complex.star_def, Complex.conj_I, neg_smul,
      ← smul_neg, neg_sub]
  rw [hH, overlap_eq_zero (by omega) (by omega), mul_zero]

/-- **lem:overlap, vanishing, for limits**: the vanishing holds for every limit in `ℋ` of real
diagonal local vectors. -/
theorem inner_adB_enV_eq_zero_of_tendsto {B : Hs d} {u : ℕ → Hs d}
    (hu : Tendsto u atTop (𝓝 B))
    (hloc : ∀ n, ∃ (f : ICfg d → ℝ) (a : ℤ) (r : ℕ), DepOn f a r ∧ u n = dvec f a r)
    {x l : ℤ} (h1 : l ≠ x - 1) (h2 : l ≠ x) :
    ⟪Complex.I • adB (tlB d) x B, enV l⟫_ℂ = 0 := by
  have h0 : Continuous fun v : Hs d => Complex.I • adB (tlB d) x v :=
    (Complex.I • adB (tlB d) x).continuous
  have hc : Continuous fun v : Hs d => ⟪Complex.I • adB (tlB d) x v, enV (d := d) l⟫_ℂ :=
    Continuous.inner (𝕜 := ℂ) h0 continuous_const
  refine tendsto_nhds_unique ((hc.tendsto B).comp hu) (tendsto_const_nhds.congr' ?_)
  refine Eventually.of_forall fun n => ?_
  obtain ⟨f, a, r, hf, hn⟩ := hloc n
  simp only [Function.comp_apply, hn, inner_adB_dvec_enV_eq_zero hf h1 h2]

/-! ### The two averages for `B = σ_1` -/

lemma vel_eq_div : vel d = ((d : ℝ) - 2) / d := by
  have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  rw [vel]; field_simp

/-- `τ(σ_1 e_{-1}e_0) = v/d²`: on `{w_{-1} = w_0 = w_1}` the steps `-1, 0` backtrack, so
`σ_1 = -1` iff `w_{-1}` is the last letter of the reduced word of the past. Here `o, p, q` are the
positions of the sites `-1, 0, 1`. -/
lemma avg_back {L n : ℕ} (o p q : Fin L) (ho : o.val = n) (hp : p.val = n + 1)
    (hq : q.val = n + 2) :
    avg (fun u : Config d L => if u o = u p ∧ u p = u q then
      (if u q = tgt (push (stk u (n + 1)) (u p)) then (-1 : ℝ) else 1) else 0) =
      vel d / (d : ℝ) ^ 2 := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have hop : o ≠ p := fun h => by rw [h] at ho; omega
  have hoq : o ≠ q := fun h => by rw [h] at ho; omega
  have hpq : p ≠ q := fun h => by rw [h] at hp; omega
  have e0 : ∀ u : Config d L, (if u o = u p ∧ u p = u q then
      (if u q = tgt (push (stk u (n + 1)) (u p)) then (-1 : ℝ) else 1) else 0) =
      if u o = u p ∧ u p = u q then (if u o = tgt (stk u n) then (-1 : ℝ) else 1) else 0 := by
    intro u
    by_cases h : u o = u p ∧ u p = u q
    · rw [if_pos h, if_pos h, stk_succ u (show n < L by omega),
        show (⟨n, by omega⟩ : Fin L) = o from Fin.ext ho.symm, ← h.1,
        push_push (reduced_stk u n), ← h.2, ← h.1]
    · rw [if_neg h, if_neg h]
  simp_rw [e0]
  rw [avg_update hd0 q]
  have e1 : ∀ u : Config d L,
      (∑ c, (if (Function.update u q c) o = (Function.update u q c) p ∧
        (Function.update u q c) p = (Function.update u q c) q then
        (if (Function.update u q c) o = tgt (stk (Function.update u q c) n) then (-1 : ℝ)
          else 1) else 0)) / d =
      (if u o = u p then (if u o = tgt (stk u n) then (-1 : ℝ) else 1) else 0) / d := by
    intro u
    simp_rw [Function.update_self, Function.update_of_ne hoq, Function.update_of_ne hpq,
      stk_update_of_le u (show n ≤ q.val by omega)]
    by_cases h : u o = u p
    · simp only [h, true_and]; rw [Finset.sum_ite_eq]; simp
    · simp [h]
  simp_rw [e1]
  rw [avg_update hd0 p]
  have e2 : ∀ u : Config d L,
      (∑ c, (if (Function.update u p c) o = (Function.update u p c) p then
        (if (Function.update u p c) o = tgt (stk (Function.update u p c) n) then (-1 : ℝ)
          else 1) else 0) / d) / d =
      (if u o = tgt (stk u n) then (-1 : ℝ) else 1) / d / d := by
    intro u
    simp_rw [Function.update_self, Function.update_of_ne hop,
      stk_update_of_le u (show n ≤ p.val by omega)]
    rw [← Finset.sum_div, Finset.sum_ite_eq]; simp
  simp_rw [e2]
  rw [avg_update hd0 o]
  have e3 : ∀ u : Config d L,
      (∑ c, (if (Function.update u o c) o = tgt (stk (Function.update u o c) n) then (-1 : ℝ)
        else 1) / d / d) / d = vel d / (d : ℝ) ^ 2 := by
    intro u
    simp_rw [Function.update_self, stk_update_of_le u (show n ≤ o.val by omega)]
    rw [← Finset.sum_div, ← Finset.sum_div, sum_ite_letter, vel_eq_div]
    field_simp; ring
  simp_rw [e3]
  exact avg_const hd0 _

/-- The main term of `τ(σ_1 e_0)`: `E[1{w_0 = w_1}(1{w_0 = t} - 1{w_0 ≠ t})] = -v/d`, `t` the
last letter of the reduced word of the past. -/
lemma avg_fwd {L n : ℕ} (p q : Fin L) (hp : p.val = n + 1) (hq : q.val = n + 2) :
    avg (fun u : Config d L => if u p = u q then
      (if u p = tgt (stk u (n + 1)) then (1 : ℝ) else -1) else 0) = -(vel d / d) := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have hpq : p ≠ q := fun h => by rw [h] at hp; omega
  rw [avg_update hd0 q]
  have e1 : ∀ u : Config d L,
      (∑ c, (if (Function.update u q c) p = (Function.update u q c) q then
        (if (Function.update u q c) p = tgt (stk (Function.update u q c) (n + 1)) then (1 : ℝ)
          else -1) else 0)) / d =
      (if u p = tgt (stk u (n + 1)) then (1 : ℝ) else -1) / d := by
    intro u
    simp_rw [Function.update_self, Function.update_of_ne hpq,
      stk_update_of_le u (show n + 1 ≤ q.val by omega)]
    rw [Finset.sum_ite_eq]; simp
  simp_rw [e1]
  rw [avg_update hd0 p]
  have e2 : ∀ u : Config d L,
      (∑ c, (if (Function.update u p c) p = tgt (stk (Function.update u p c) (n + 1)) then
        (1 : ℝ) else -1) / d) / d = -(vel d / d) := by
    intro u
    simp_rw [Function.update_self, stk_update_of_le u (show n + 1 ≤ p.val by omega)]
    rw [← Finset.sum_div, sum_ite_letter, vel_eq_div]
    field_simp; ring
  simp_rw [e2]
  exact avg_const hd0 _

/-- Away from the root, `σ_1 = 1{w_0 = t} - 1{w_0 ≠ t}` on `{w_0 = w_1}`. -/
lemma abs_fwd_sub_le {L n : ℕ} (p q : Fin L) (u : Config d L) :
    |(if u p = u q then (if u q = tgt (push (stk u (n + 1)) (u p)) then (-1 : ℝ) else 1)
        else 0) -
      (if u p = u q then (if u p = tgt (stk u (n + 1)) then (1 : ℝ) else -1) else 0)| ≤
      2 * (if dep u (n + 1) ≤ 1 then 1 else 0) := by
  by_cases h : u p = u q
  · rw [if_pos h, if_pos h, ← h]
    by_cases hg : 2 ≤ (stk u (n + 1)).length
    · rw [psi_good (reduced_stk u (n + 1)) hg, sub_self, abs_zero]; positivity
    · have h1 : dep u (n + 1) ≤ 1 := by unfold dep; omega
      rw [if_pos h1, mul_one, abs_le]
      constructor <;> split_ifs <;> norm_num
  · rw [if_neg h, if_neg h, sub_self, abs_zero]; positivity

/-! ### The overlap `τ(j^σ_0 𝓔_{-1}) = -4v/d` -/

/-- The overlap of the approximate current `i[e_0, σ^{(s+2)}_1]` with `𝓔_{-1}` is `-4v/d` up to
the probability that the walk of the past is within distance one of the root. -/
lemma norm_inner_jR_enV_sub_le (hd : 3 ≤ d) (s : ℕ) :
    ‖⟪Complex.I • adB (tlB d) 0 (sigmaR (s + 1 + 1) (0 + 1)), enV (d := d) (-1)⟫_ℂ -
      ((-(4 * vel d / d) : ℝ) : ℂ)‖ ≤ 4 * (3 / 2) * (17 / 18 : ℝ) ^ (s + 1) := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have h := inner_adB_dvec_enV (d := d) (sigLoc (s + 1 + 1) (0 + 1))
    (a := 0 + 1 - ((s + 1 + 1 : ℕ) : ℤ)) (x := 0) (l := -1) (L := s + 1 + 1 + 1) (m := s)
    (by push_cast; ring) (by push_cast; ring) (by omega)
  rw [show sigmaR (d := d) (s + 1 + 1) (0 + 1) =
    dvec (sigLoc (s + 1 + 1) (0 + 1)) (0 + 1 - ((s + 1 + 1 : ℕ) : ℤ)) (s + 1 + 1 + 1) from rfl, h]
  have hσ : ∀ u : Config d (s + 1 + 1 + 1),
      sigLoc (s + 1 + 1) (0 + 1) (ex (0 + 1 - ((s + 1 + 1 : ℕ) : ℤ)) (s + 1 + 1 + 1) u) =
        if u ⟨s + 2, by omega⟩ = tgt (push (stk u (s + 1)) (u ⟨s + 1, by omega⟩)) then -1
          else 1 :=
    fun u => sigLoc_cur (s + 1) 0 u _ _ rfl rfl
  simp_rw [hσ]
  rw [avg_back (d := d) (n := s) ⟨s, by omega⟩ ⟨s + 1, by omega⟩ ⟨s + 2, by omega⟩ rfl rfl rfl]
  have hH := avg_fwd (d := d) (n := s) (L := s + 1 + 1 + 1) ⟨s + 1, by omega⟩ ⟨s + 2, by omega⟩
    rfl rfl
  have hE : |avg (fun u : Config d (s + 1 + 1 + 1) =>
      if u ⟨s + 1, by omega⟩ = u ⟨s + 2, by omega⟩ then
        (if u ⟨s + 2, by omega⟩ = tgt (push (stk u (s + 1)) (u ⟨s + 1, by omega⟩)) then
          (-1 : ℝ) else 1) else 0) - -(vel d / d)| ≤ 2 * ((3 / 2) * (17 / 18 : ℝ) ^ (s + 1)) := by
    rw [← hH, ← avg_sub]
    refine (abs_avg_le _).trans ?_
    refine (avg_mono fun u => abs_fwd_sub_le (n := s) _ _ u).trans ?_
    rw [avg_mul_left]
    have hb := avg_dep_le_le (L := s + 1 + 1 + 1) hd (show s + 1 ≤ s + 1 + 1 + 1 by omega) 1
    rw [pow_one] at hb
    linarith
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have e : 2 * avg (fun u : Config d (s + 1 + 1 + 1) =>
      if u ⟨s + 1, by omega⟩ = u ⟨s + 2, by omega⟩ then
        (if u ⟨s + 2, by omega⟩ = tgt (push (stk u (s + 1)) (u ⟨s + 1, by omega⟩)) then
          (-1 : ℝ) else 1) else 0) - 2 * d * (vel d / (d : ℝ) ^ 2) - -(4 * vel d / d) =
      2 * (avg (fun u : Config d (s + 1 + 1 + 1) =>
      if u ⟨s + 1, by omega⟩ = u ⟨s + 2, by omega⟩ then
        (if u ⟨s + 2, by omega⟩ = tgt (push (stk u (s + 1)) (u ⟨s + 1, by omega⟩)) then
          (-1 : ℝ) else 1) else 0) - -(vel d / d)) := by
    field_simp; ring
  rw [e, abs_mul, abs_two]
  linarith

/-- **The overlap used in the lower bound of thm:hidden** (lem:overlap, first formula, with
`j = 0`): `τ(j^σ_0 𝓔_{-1}) = ⟨j^σ_0, 𝓔_{-1}⟩ = -4v/d`. -/
theorem inner_jHid_enV (hd : 3 ≤ d) :
    ⟪jHid (d := d) 0, enV (-1)⟫_ℂ = ((-(4 * vel d / d) : ℝ) : ℂ) := by
  have h1 : Tendsto (fun s : ℕ =>
      ⟪Complex.I • adB (tlB d) 0 (sigmaR (s + 1 + 1) (0 + 1)), enV (d := d) (-1)⟫_ℂ) atTop
      (𝓝 ⟪jHid (d := d) 0, enV (-1)⟫_ℂ) :=
    Filter.Tendsto.inner (𝕜 := ℂ) ((tendsto_jR hd 0).comp (tendsto_add_atTop_nat 1))
      tendsto_const_nhds
  have h2 : Tendsto (fun s : ℕ =>
      ⟪Complex.I • adB (tlB d) 0 (sigmaR (s + 1 + 1) (0 + 1)), enV (d := d) (-1)⟫_ℂ) atTop
      (𝓝 ((-(4 * vel d / d) : ℝ) : ℂ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun s => norm_nonneg _) (fun s => norm_inner_jR_enV_sub_le hd s) ?_
    simpa using tendsto_geom (4 * (3 / 2)) 1
  exact tendsto_nhds_unique h1 h2

/-- `⟨ĵ, Ẽ⟩ = τ(j^σ_0 𝓔_{-1}) = -4v/d`. -/
theorem inner_jK_enK (hd : 3 ≤ d) : ⟪jK hd, enK (d := d)⟫_ℂ = ((-(4 * vel d / d) : ℝ) : ℂ) := by
  show ⟪jHat (d := d), enV (-2)⟫_ℂ = _
  rw [jHat, show enV (d := d) (-2) = Sh (-1) (enV (-1)) by rw [Sh_enV]; norm_num,
    LinearIsometryEquiv.inner_map_map, inner_jHid_enV hd]

/-- `⟨V_E a, Ẽ⟩ = -⟨ĵ, Ẽ⟩ = 4v/d` (eq:VE and `Ẽ ∈ Ran P`). -/
theorem inner_VE_aK_enK (hd : 3 ≤ d) :
    ⟪VE (tlB d) (aK hd), enK⟫_ℂ = ((4 * vel d / d : ℝ) : ℂ) := by
  rw [VE_aHid, inner_neg_left, PE, Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.2 enK_mem_kerK0, inner_jK_enK hd]
  push_cast; ring

end Overlap

/-! ### The lower bound -/

section Lower

variable {d : ℕ} [NeZero d] (hd : 3 ≤ d)

/-- **thm:hidden (lower bound)**: `d_B ≥ 4v²/(d²-1)`. By eq:VE, `⟨V_E a, Ẽ⟩ = 4v/d`; by the
Cauchy–Schwarz inequality for `|V_E|`, `(4v/d)² ≤ d_B ⟨Ẽ, |V_E|Ẽ⟩ ≤ d_B ‖Ẽ‖ ‖V_E Ẽ‖`, and
`‖Ẽ‖ ‖V_E Ẽ‖ ≤ ‖Ẽ‖ ‖2ẽ - C̃‖ = 4(1 - d⁻²)` (lem:energy-current (iii)). -/
theorem le_dB : 4 * vel d ^ 2 / ((d : ℝ) ^ 2 - 1) ≤ dB hd := by
  set hS := specRes_eulerP (tlB d)
  have hA := isSelfAdjoint_VE (tlB d)
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hdR : (d : ℝ) ≠ 0 := by positivity
  have hv : 0 < vel d := by rw [vel_eq_div]; exact div_pos (by linarith) (by linarith)
  set c := 4 * vel d / d with hc_def
  have hc : 0 < c := by positivity
  have hre : (⟪aK hd, VE (tlB d) enK⟫_ℂ).re = c := by
    rw [← ContinuousLinearMap.adjoint_inner_left, hA.adjoint_eq, inner_VE_aK_enK hd,
      Complex.ofReal_re]
  set α := ‖enK (d := d)‖
  set β := ‖(2 : ℂ) • ebK (d := d) - ccK‖
  have hδ : 0 < 1 - 1 / (d : ℝ) ^ 2 := by
    have : 1 / (d : ℝ) ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
    linarith
  have hα2 : α ^ 2 = 2 * (1 - 1 / (d : ℝ) ^ 2) := norm_enK_sq
  have hβ2 : β ^ 2 = 8 * (1 - 1 / (d : ℝ) ^ 2) := norm_two_ebK_sub_ccK_sq
  have hα : 0 < α := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h => ?_
    rw [← h] at hα2; nlinarith
  have hβ : 0 < β := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h => ?_
    rw [← h] at hβ2; nlinarith
  have hαβ : α * β = 4 * (1 - 1 / (d : ℝ) ^ 2) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow, hα2, hβ2]; ring
  have hVE : ‖VE (tlB d) enK‖ ≤ β := by
    rw [VE, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, PE,
      Submodule.starProjection_eq_self_iff.2 enK_mem_kerK0, Kd_enK, map_neg, norm_neg]
    exact Submodule.norm_starProjection_apply_le _ _
  have hq := integral_abs_sm_le hA hS enK hVE (div_pos hα hβ)
  have hq' : ∫ w, |w| ∂(hS.sm enK) ≤ α * β := by
    refine hq.trans (le_of_eq ?_)
    field_simp; ring
  set N := α * β with hN
  have hN0 : 0 < N := mul_pos hα hβ
  have hmain := two_re_inner_le hA hS (aK hd) enK (div_pos hN0 hc)
  rw [hre] at hmain
  have hdB : ∫ w, |w| ∂(hS.sm (aK hd)) = dB hd := rfl
  rw [hdB] at hmain
  have h1 : (N / c)⁻¹ * ∫ w, |w| ∂(hS.sm enK) ≤ c := by
    rw [inv_div]
    calc c / N * ∫ w, |w| ∂(hS.sm enK) ≤ c / N * N :=
          mul_le_mul_of_nonneg_left hq' (by positivity)
      _ = c := by field_simp
  have h2 : c ≤ N / c * dB hd := by linarith
  have h3' : c ^ 2 / N ≤ dB hd := by
    rw [div_le_iff₀ hN0]
    have := mul_le_mul_of_nonneg_left h2 hc.le
    calc c ^ 2 = c * c := sq c
      _ ≤ c * (N / c * dB hd) := this
      _ = dB hd * N := by field_simp
  refine le_trans (le_of_eq ?_) h3'
  rw [hαβ, hc_def]
  have : (d : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp

/-- **thm:hidden (lower bound), in terms of `𝒟`**: `𝒟 ≥ 2/(d²-1)`. -/
theorem le_diffCoef : 2 / ((d : ℝ) ^ 2 - 1) ≤ diffCoef hd := by
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hv : 0 < vel d := by rw [vel_eq_div]; exact div_pos (by linarith) (by linarith)
  rw [diffCoef, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) (le_dB hd)
  have : (d : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp
  ring

end Lower

end Kpz.Singlet
