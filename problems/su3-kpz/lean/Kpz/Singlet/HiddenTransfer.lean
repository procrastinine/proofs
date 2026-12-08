import Kpz.Singlet.FibreU
import Kpz.Singlet.Euler
import Kpz.Singlet.EulerScale

/-!
# Hidden transfer and the coefficient `d_B` (eq:dB, thm:hidden)

For `d ≥ 3` and the Temperley–Lieb chain, `V_σ(t) = ‖∫_0^t τ_u(j^σ_0) du‖²` (`hidV`) is the
variance of the hidden charge transferred through the bond `(0,1)`.

* `hidV_eq` (Plancherel): `V_σ(t) = ∫ ‖(U_t(k) - 1)a‖² / D_k² dk/2π`. The fibre of
  `∫_0^t τ_u(j^σ_0) du` is `-(U_t(k) - 1)a / (1 - e^{-ik})`, because `Ka = i(j_0 - j_{-1})`
  (lem:hidden(iv)).
* eq:dB: `V_E` is self-adjoint (`isSelfAdjoint_VE`), `s ↦ e^{isV_E}` is a unitary group
  (`uGroup_expOp`), `μ_a` (`muA`) is the spectral measure of `V_E` at `a`, characterized by
  `∫ e^{isw} dμ_a(w) = ⟨a, e^{isV_E}a⟩` (`charFun_muA`), of mass `1 - v² = 4(d-1)/d²`
  (`muA_real_univ`); `d_B = ∫ |w| dμ_a(w)` (`dB`) and `𝒟 = d_B/(2v²)` (`diffCoef`).
* thm:hidden, asymptotics (`tendsto_hidV`): `V_σ(t)/|t| → d_B` as `|t| → ∞`. On the scale
  `k = ξ/t` the integrand converges by lem:euler (`euler_limit`) and is dominated by
  `min(π²‖a‖²/ξ², ‖ĵ‖²)`; the limit is identified by `∫ (2 - 2cos ξw)/ξ² dξ = 2π|w|` and
  Fubini.
* thm:hidden, upper bound (`dB_le`, `diffCoef_le`): `d_B ≤ ‖a‖‖ĵ‖ = 4√2(d-1)/d²`, from
  `∫ w² dμ_a ≤ ‖V_E a‖² ≤ ‖ĵ‖²` (Fatou) and `|w| ≤ (λw² + λ⁻¹)/2`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Filter Topology MeasureTheory Kpz.Setting Kpz.Rows Kpz.Fibre Kpz.Transport
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Singlet

variable {d : ℕ} [NeZero d]

/-- `∫_0^t τ_u(j^σ_0) du`: the hidden charge `Σ_{l ≤ 0} σ_l` transferred through the bond
`(0,1)` up to time `t`. -/
def hidN (t : ℝ) : Hs d := ∫ u in (0 : ℝ)..t, (tlB d).U u (jHid 0)

/-- `V_σ(t) = ‖∫_0^t τ_u(j^σ_0) du‖²`. -/
def hidV (t : ℝ) : ℝ := ‖hidN (d := d) t‖ ^ 2

/-- Integrals over the circle with `dk/2π` are integrals over `(-π, π]` with `dk/2π`. -/
lemma integral_muT_eq (g : TT → ℝ) : ∫ θ, g θ ∂muT = ∫ k : ℝ, g k ∂brillouin := by
  rw [AddCircle.integral_haarAddCircle, ← AddCircle.integral_preimage (T := 2 * Real.pi) (-Real.pi) g,
    brillouin, integral_smul_measure, show -Real.pi + 2 * Real.pi = Real.pi by ring, smul_eq_mul,
    smul_eq_mul, ENNReal.toReal_ofReal (by positivity)]

/-- An a.e. statement on the circle holds for a.e. `k` with respect to `dk/2π` on `(-π, π]`. -/
lemma ae_brillouin_of_ae_muT {p : TT → Prop} (h : ∀ᵐ θ ∂muT, p θ) :
    ∀ᵐ k : ℝ ∂brillouin, p k := by
  have h1 : ∀ᵐ θ ∂(volume : Measure TT), p θ := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    exact Measure.ae_smul_measure h _
  have h2 := (AddCircle.measurePreserving_mk (2 * Real.pi) (-Real.pi)).quasiMeasurePreserving.ae h1
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at h2
  unfold brillouin
  exact Measure.ae_smul_measure h2 _

/-- `‖1 - e^{-ik}‖ = D_k`. -/
lemma norm_one_sub_fourier (k : ℝ) : ‖(1 : ℂ) - fourier (-1) (k : TT)‖ = Dk k := by
  rw [fourier_coe_eq_ph, ph_eq k 1, ← norm_neg, neg_sub]
  exact norm_ck k

/-- If `F - e^{-iθ}F = -(f - b)` in `L²(𝕋; E)`, then `|1 - e^{-iθ}| ‖F(θ)‖ = ‖f(θ) - b‖` a.e. -/
lemma ae_norm_of_sub_mulF {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {F : Lp E 2 muT} {f : C(TT, E)} {b : E}
    (h : F - mulF (-1) F = -(ContinuousMap.toLp 2 muT ℂ f - WK 0 b)) :
    ∀ᵐ θ ∂muT, ‖(1 : ℂ) - fourier (-1) θ‖ * ‖F θ‖ = ‖f θ - b‖ := by
  have hk : ∀ θ, (F - mulF (-1) F) θ = (-(ContinuousMap.toLp 2 muT ℂ f - WK 0 b)) θ :=
    fun θ => by rw [h]
  filter_upwards [Lp.coeFn_sub F (mulF (-1) F), coeFn_mulF (-1) F,
    Lp.coeFn_neg (ContinuousMap.toLp 2 muT ℂ f - WK 0 b),
    Lp.coeFn_sub (ContinuousMap.toLp 2 muT ℂ f) (WK 0 b),
    ContinuousMap.coeFn_toLp (p := 2) (μ := muT) (𝕜 := ℂ) f, coeFn_WK 0 b]
    with θ h2 h3 h4 h5 h6 h7
  have h1 := hk θ
  rw [h2, Pi.sub_apply, h3, h4, Pi.neg_apply, h5, Pi.sub_apply, h6, h7, fourier_zero,
    one_smul] at h1
  rw [← norm_smul, sub_smul, one_smul, h1, norm_neg]

lemma norm_ph_one_sub (k : ℝ) : ‖Fibre.ph k 1 - 1‖ = Dk k := by
  have e : Fibre.ph k 1 - 1 = Fibre.ph k 1 * (1 - Fibre.ph k (-1)) := by
    have h0 : Fibre.ph k 1 * Fibre.ph k (-1) = 1 := by
      unfold Fibre.ph
      rw [← Complex.exp_add]
      push_cast
      ring_nf
      exact Complex.exp_zero
    rw [mul_sub, mul_one, h0]
  rw [e, norm_mul, Fibre.norm_ph, one_mul, ← fourier_coe_eq_ph, norm_one_sub_fourier]

section TL

variable (hd : 3 ≤ d)
include hd

lemma jHid_zero_mem_H0 : jHid (d := d) 0 ∈ H0 := by
  rw [jHid_zero_eq]; exact Sh_mem_H0 1 (Kf_le_H0 (jHat_mem_Kf hd))

lemma continuous_U_jHid (l : ℤ) : Continuous fun u => (tlB d).U u (jHid (d := d) l) :=
  (tlB d).continuous_U _

lemma hidN_mem_H0 (t : ℝ) : hidN (d := d) t ∈ H0 := by
  have hc := continuous_U_jHid (d := d) hd 0
  show tau (hidN (d := d) t) = 0
  rw [tau_eq_inner, hidN, ← innerSL_apply_apply ℂ,
    ← (innerSL ℂ (one : Hs d)).intervalIntegral_comp_comm (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 t)]
  have : ∀ u, innerSL ℂ (one : Hs d) ((tlB d).U u (jHid 0)) = 0 := fun u => by
    rw [innerSL_apply_apply, ← tau_eq_inner]
    exact (tlB d).U_mem_H0 u (jHid_zero_mem_H0 hd)
  simp [this]

/-- `N_t - 𝖲^{-1} N_t = -(U_t a - a)`: the hidden charge is conserved (lem:hidden (iv)). -/
lemma hidN_sub (t : ℝ) :
    hidN (d := d) t - Sh (-1) (hidN t) = -((tlB d).U t aHid - aHid) := by
  have h0 := (continuous_U_jHid (d := d) hd 0).intervalIntegrable (μ := MeasureTheory.volume) 0 t
  have h1 := (continuous_U_jHid (d := d) hd (-1)).intervalIntegrable (μ := MeasureTheory.volume) 0 t
  rw [U_sub_eq_integral (tlB d) (graphK_aHid hd) t]
  have e1 : Sh (-1) (hidN (d := d) t) = ∫ u in (0 : ℝ)..t, (tlB d).U u (jHid (-1)) := by
    rw [hidN, ← ShL_apply, ← (ShL (d := d) (-1)).intervalIntegral_comp_comm h0]
    refine intervalIntegral.integral_congr fun u _ => ?_
    show ShL (-1) ((tlB d).U u (jHid 0)) = (tlB d).U u (jHid (-1))
    rw [ShL_apply, ← (tlB d).U_Sh, Sh_jHid hd]
    norm_num
  have e2 : ∀ u, (tlB d).U u (Complex.I • Complex.I • (jHid (d := d) 0 - jHid (-1))) =
      -((tlB d).U u (jHid 0) - (tlB d).U u (jHid (-1))) := by
    intro u
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, map_sub]
  simp_rw [e2]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_sub h0 h1, e1, hidN, neg_neg]

/-- The fibre identity behind `hidV_eq`: `(1 - e^{-ik}) N̂_t(k) = -(U_t(k) - 1) a`, in norm. -/
lemma ae_norm_fibL2_hidN (t : ℝ) :
    ∀ᵐ θ ∂muT, ‖(1 : ℂ) - fourier (-1) θ‖ *
        ‖fibL2 (⟨hidN t, hidN_mem_H0 hd t⟩ : (H0 : Submodule ℂ (Hs d))) θ‖ =
      ‖UfC (tlB d) t (aK hd) θ - aK hd‖ := by
  set N : (H0 : Submodule ℂ (Hs d)) := ⟨hidN t, hidN_mem_H0 hd t⟩ with hN
  set a := aK (d := d) hd
  have eqH : N - ⟨Sh (-1) (N : Hs d), Sh_mem_H0 (-1) N.2⟩ =
      -((⟨(tlB d).U t (a : Hs d), U_mem_H0_Kf (tlB d) t a⟩ : (H0 : Submodule ℂ (Hs d))) -
        ⟨(a : Hs d), Kf_le_H0 a.2⟩) :=
    Subtype.ext (hidN_sub hd t)
  clear_value N a
  have key : fibL2 N - mulF (-1) (fibL2 N) =
      -(ContinuousMap.toLp 2 muT ℂ (UfC (tlB d) t a) - WK 0 a) := by
    rw [← fibL2_Sh (-1) N, ← fibL2_U_Kf (tlB d) t a, ← fibL2_Kf a, ← map_sub, ← map_sub,
      ← map_neg, eqH]
  exact ae_norm_of_sub_mulF key

/-- **The Plancherel formula for `V_σ`**: `V_σ(t) = ∫ ‖(U_t(k) - 1)a‖² / D_k² dk/2π`. -/
theorem hidV_eq (t : ℝ) :
    hidV (d := d) t = ∫ k : ℝ, ‖(tlB d).Uf t k (aK hd) - aK hd‖ ^ 2 / Dk k ^ 2 ∂brillouin := by
  have hb := ae_brillouin_of_ae_muT (ae_norm_fibL2_hidN hd t)
  rw [hidV, show hidN (d := d) t =
      ((⟨hidN t, hidN_mem_H0 hd t⟩ : (H0 : Submodule ℂ (Hs d))) : Hs d) from rfl,
    ← integral_norm_sq_fibL2, integral_muT_eq]
  refine integral_congr_ae ?_
  filter_upwards [hb, ae_brillouin_Dk] with k hk hD
  rw [norm_one_sub_fourier, UfC_coe] at hk
  rw [← hk]
  field_simp

end TL

/-! ### Unitary groups generated by bounded operators -/

section Group

open Kpz.Inputs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {V : ℝ → E →L[ℂ] E}

/-- `‖V_t x - x‖ ≤ |t| ‖A x‖` for `x` in the domain of the generator `A` of `V`. -/
theorem IsGen.norm_sub_le (hV : UGroup V) {x y : E} (h : IsGen V x y) (t : ℝ) :
    ‖V t x - x‖ ≤ |t| * ‖y‖ := by
  have hd : ∀ s ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt (fun s => V s x) (V s (Complex.I • y)) Set.univ s :=
    fun s _ => (IsGen.hasDerivAt hV h s).hasDerivWithinAt
  have hb : ∀ s ∈ (Set.univ : Set ℝ), ‖V s (Complex.I • y)‖ ≤ ‖y‖ := fun s _ => by
    rw [ugroup_norm hV, norm_smul, Complex.norm_I, one_mul]
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb convex_univ
    (Set.mem_univ 0) (Set.mem_univ t)
  rwa [hV.zero, one_apply_eq_self, sub_zero, Real.norm_eq_abs, mul_comm] at this

/-- For a self-adjoint bounded `A`, `s ↦ e^{isA}` is a strongly continuous unitary group. -/
theorem uGroup_expOp {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) : UGroup (expOp A) where
  zero := expOp_zero A
  add s t := by
    unfold expOp
    rw [add_smul]
    have hr := NormedSpace.expSeries_radius_eq_top ℂ (E →L[ℂ] E)
    exact NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ)
      (((Commute.refl _).smul_left s).smul_right t) (hr.symm ▸ edist_lt_top _ _)
      (hr.symm ▸ edist_lt_top _ _)
  adj t := by
    unfold expOp
    rw [← ContinuousLinearMap.star_eq_adjoint, NormedSpace.star_exp, star_smul, star_smul,
      hA.star_eq, Complex.star_def, Complex.conj_I, star_trivial, neg_smul, smul_neg, ← neg_smul]
  cont v := continuous_iff_continuousAt.2 fun s => (hasDerivAt_expOp A v s).continuousAt

/-- `x ∈ D(A)` for the generator `A` of `e^{isA}`, with `A x` the bounded operator applied. -/
lemma isGen_expOp (A : E →L[ℂ] E) (x : E) : IsGen (expOp A) x (A x) := by
  have h := hasDerivAt_expOp A x 0
  rw [expOp_zero, one_apply_eq_self] at h
  exact h

lemma isSelfAdjoint_starProjection_comp {S : Submodule ℂ E} [S.HasOrthogonalProjection]
    {B : E →L[ℂ] E} (hB : IsSelfAdjoint B) :
    IsSelfAdjoint (S.starProjection ∘L B ∘L S.starProjection) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at hB ⊢
  intro x y
  calc ⟪S.starProjection (B (S.starProjection x)), y⟫_ℂ
      = ⟪B (S.starProjection x), S.starProjection y⟫_ℂ :=
        Submodule.inner_starProjection_left_eq_right _ _ _
    _ = ⟪S.starProjection x, B (S.starProjection y)⟫_ℂ := hB _ _
    _ = ⟪x, S.starProjection (B (S.starProjection y))⟫_ℂ :=
        Submodule.inner_starProjection_left_eq_right _ _ _

/-- **The second moment of a spectral measure**: if `‖V_s u - u‖ ≤ |s| C` for all `s`, then
`∫ w² dμ_u ≤ C²` (Fatou, from `‖V_s u - u‖² = ∫ (2 - 2cos sw) dμ_u`). -/
theorem integral_sq_le_of_norm_sub_le {P : Set ℝ → E →L[ℂ] E} (hS : SpecRes V P)
    (hV : UGroup V) {u : E} {C : ℝ} (h : ∀ s, ‖V s u - u‖ ≤ |s| * C) :
    Integrable (fun w : ℝ => w ^ 2) (hS.sm u) ∧ ∫ w, w ^ 2 ∂(hS.sm u) ≤ C ^ 2 := by
  set μ := hS.sm u
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (h 1); simpa using this
  set f : ℕ → ℝ → ℝ := fun n w => (n * Dk (w / n)) ^ 2 with hf
  have hfe : ∀ n : ℕ, ∀ w, f n w = (n : ℝ) ^ 2 * (2 - 2 * Real.cos (w * (1 / n))) := by
    intro n w
    show ((n : ℝ) * Dk (w / n)) ^ 2 = _
    rw [mul_pow, Dk_sq, mul_one_div]
  have hfi : ∀ n : ℕ, Integrable (f n) μ := fun n => by
    rw [show f n = fun w => (n : ℝ) ^ 2 * (2 - 2 * Real.cos (w * (1 / n))) from funext (hfe n)]
    exact ((integrable_const 2).sub ((Kpz.Setting.integrable_cos (1 / n)).const_mul 2)).const_mul _
  have hfb : ∀ n : ℕ, ∫ w, f n w ∂μ ≤ C ^ 2 := fun n => by
    simp_rw [hfe]
    rw [integral_const_mul, ← hS.norm_sub_sq hV]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp; positivity
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have h1 := h (1 / n)
    rw [abs_of_pos (by positivity)] at h1
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    calc (n : ℝ) ^ 2 * ‖V (1 / n) u - u‖ ^ 2 ≤ (n : ℝ) ^ 2 * (1 / n * C) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = C ^ 2 := by field_simp
  have hlim : ∀ w, Tendsto (fun n : ℕ => ENNReal.ofReal (f n w)) atTop
      (𝓝 (ENNReal.ofReal (w ^ 2))) := fun w => by
    have := ((tendsto_mul_Dk_div w).comp tendsto_natCast_atTop_atTop).pow 2
    rw [sq_abs] at this
    exact ENNReal.tendsto_ofReal this
  have hmeas : ∀ n, Measurable fun w => ENNReal.ofReal (f n w) := fun n =>
    ENNReal.measurable_ofReal.comp
      ((continuous_const.mul (continuous_Dk.comp (continuous_id.div_const _))).pow 2).measurable
  have hfat := lintegral_liminf_le (μ := μ) (u := atTop) hmeas
  have hL : ∫⁻ w, ENNReal.ofReal (w ^ 2) ∂μ ≤ ENNReal.ofReal (C ^ 2) := by
    calc ∫⁻ w, ENNReal.ofReal (w ^ 2) ∂μ
        = ∫⁻ w, liminf (fun n => ENNReal.ofReal (f n w)) atTop ∂μ :=
          lintegral_congr fun w => ((hlim w).liminf_eq).symm
      _ ≤ liminf (fun n => ∫⁻ w, ENNReal.ofReal (f n w) ∂μ) atTop := hfat
      _ ≤ ENNReal.ofReal (C ^ 2) := by
          refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal (hfi n)
            (Eventually.of_forall fun w => by rw [hf]; positivity)]
          exact ENNReal.ofReal_le_ofReal (hfb n)
  have hi : Integrable (fun w : ℝ => w ^ 2) μ :=
    ⟨(continuous_pow 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun w => sq_nonneg w)).2
        (hL.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun w => sq_nonneg w)
    (continuous_pow 2).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (sq_nonneg C) hL

end Group

/-! ### `V_E`, `μ_a` and `d_B` (eq:dB) -/

section Coefficient

open Kpz.Inputs

/-- `V_E = P K' P` is self-adjoint. -/
lemma isSelfAdjoint_VE (η : Bond d) : IsSelfAdjoint (VE η) :=
  isSelfAdjoint_starProjection_comp (isSelfAdjoint_Kd η)

/-- `s ↦ e^{isV_E}` is a strongly continuous unitary group. -/
lemma uGroup_VE (η : Bond d) : UGroup (expOp (VE η)) := uGroup_expOp (isSelfAdjoint_VE η)

/-- A spectral resolution of `e^{isV_E}` (Stone's theorem and the spectral theorem,
`Kpz.Inputs.spectral`). -/
def eulerP (η : Bond d) : Set ℝ → Kf d →L[ℂ] Kf d :=
  Classical.choose (spectral _ (uGroup_VE η))

lemma specRes_eulerP (η : Bond d) : SpecRes (expOp (VE η)) (eulerP η) :=
  Classical.choose_spec (spectral _ (uGroup_VE η))

variable (hd : 3 ≤ d)

/-- `μ_a(E) = ⟨a, 1_E(V_E) a⟩` (eq:dB): the spectral measure of `V_E` at `a`. It is the finite
measure with `∫ e^{isw} dμ_a(w) = ⟨a, e^{isV_E}a⟩` (`charFun_muA`), which determines it
(`Kpz.Inputs.SpecRes.sm_eq_of_charFun`). -/
def muA : Measure ℝ := (specRes_eulerP (tlB d)).sm (aK hd)

instance : IsFiniteMeasure (muA hd) := by unfold muA; infer_instance

lemma charFun_muA (s : ℝ) :
    charFun (muA hd) s = ⟪aK hd, expOp (VE (tlB d)) s (aK hd)⟫_ℂ :=
  (specRes_eulerP (tlB d)).charFun_sm _ s

lemma norm_aK_sq : ‖aK hd‖ ^ 2 = 4 * ((d : ℝ) - 1) / (d : ℝ) ^ 2 := by
  have e : ‖aK hd‖ = ‖aDen (d := d) 0‖ := rfl
  rw [e, (norm_aDen_sq hd 0).1, (norm_aDen_sq hd 0).2]

lemma norm_jK_sq : ‖jK hd‖ ^ 2 = 8 * ((d : ℝ) - 1) / (d : ℝ) ^ 2 := by
  have e : ‖jK hd‖ = ‖jHid (d := d) 0‖ := (Sh (-1)).norm_map _
  rw [e, norm_jHid_sq hd 0]

/-- `μ_a` has mass `‖a‖² = 1 - v² = 4(d-1)/d²`. -/
lemma muA_real_univ : (muA hd).real Set.univ = 4 * ((d : ℝ) - 1) / (d : ℝ) ^ 2 := by
  rw [muA, (specRes_eulerP (tlB d)).sm_real_univ, norm_aK_sq hd]

/-- `∫ w² dμ_a ≤ ‖V_E a‖² ≤ ‖ĵ‖²`. -/
lemma integral_sq_muA_le :
    Integrable (fun w : ℝ => w ^ 2) (muA hd) ∧ ∫ w, w ^ 2 ∂(muA hd) ≤ ‖jK hd‖ ^ 2 :=
  integral_sq_le_of_norm_sub_le (specRes_eulerP (tlB d)) (uGroup_VE (tlB d)) fun s => by
    have h := IsGen.norm_sub_le (uGroup_VE (tlB d)) (isGen_expOp (VE (tlB d)) (aK hd)) s
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg s))
    rw [VE_aHid, norm_neg]
    exact Submodule.norm_starProjection_apply_le _ _

lemma integrable_abs_muA : Integrable (fun w : ℝ => |w|) (muA hd) := by
  refine (((integral_sq_muA_le hd).1.add (integrable_const 1)).div_const 2).mono'
    continuous_abs.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_abs]
  show |w| ≤ (w ^ 2 + 1) / 2
  nlinarith [sq_nonneg (|w| - 1), sq_abs w]

/-- `d_B = ⟨a, |V_E| a⟩ = ∫ |w| dμ_a(w)` (eq:dB). -/
def dB : ℝ := ∫ w, |w| ∂(muA hd)

/-- `𝒟 = d_B/(2v²)` (eq:dB). -/
def diffCoef : ℝ := dB hd / (2 * vel d ^ 2)

/-- The limit integral: `∫ ‖(e^{iξV_E} - 1)a‖²/ξ² dξ = 2π d_B`. -/
theorem integral_euler_eq
    (hG : Integrable fun ξ : ℝ => ‖expOp (VE (tlB d)) ξ (aK hd) - aK hd‖ ^ 2 / ξ ^ 2) :
    ∫ ξ : ℝ, ‖expOp (VE (tlB d)) ξ (aK hd) - aK hd‖ ^ 2 / ξ ^ 2 = 2 * Real.pi * dB hd := by
  set hS := specRes_eulerP (tlB d)
  set μ := muA hd with hμ
  have hV := uGroup_VE (tlB d)
  set h : ℝ → ℝ → ℝ := fun ξ w => (2 - 2 * Real.cos (w * ξ)) / ξ ^ 2 with hh
  have hnn : ∀ ξ w, 0 ≤ h ξ w := fun ξ w =>
    div_nonneg (by linarith [Real.cos_le_one (w * ξ)]) (sq_nonneg ξ)
  have hG' : ∀ ξ, ∫ w, h ξ w ∂μ = ‖expOp (VE (tlB d)) ξ (aK hd) - aK hd‖ ^ 2 / ξ ^ 2 := by
    intro ξ
    rw [hh, integral_div, hS.norm_sub_sq hV ξ]
    rfl
  have hmeas : AEStronglyMeasurable (Function.uncurry h) ((volume : Measure ℝ).prod μ) := by
    refine Measurable.aestronglyMeasurable ?_
    rw [hh]
    fun_prop
  have hint : Integrable (Function.uncurry h) ((volume : Measure ℝ).prod μ) := by
    rw [integrable_prod_iff hmeas]
    refine ⟨Eventually.of_forall fun ξ => ?_, ?_⟩
    · exact ((integrable_const 2).sub ((Kpz.Setting.integrable_cos ξ).const_mul 2)).div_const _
    · refine hG.congr (Eventually.of_forall fun ξ => ?_)
      simp only [Function.uncurry_apply_pair]
      rw [← hG' ξ]
      exact integral_congr_ae (Eventually.of_forall fun w => (Real.norm_of_nonneg (hnn ξ w)).symm)
  calc ∫ ξ : ℝ, ‖expOp (VE (tlB d)) ξ (aK hd) - aK hd‖ ^ 2 / ξ ^ 2
      = ∫ ξ : ℝ, ∫ w, h ξ w ∂μ := integral_congr_ae (Eventually.of_forall fun ξ => (hG' ξ).symm)
    _ = ∫ w, (∫ ξ : ℝ, h ξ w) ∂μ := integral_integral_swap hint
    _ = ∫ w, 2 * Real.pi * |w| ∂μ :=
        integral_congr_ae (Eventually.of_forall fun w => integral_two_sub_two_cos_div_sq w)
    _ = 2 * Real.pi * dB hd := by rw [integral_const_mul, dB]

end Coefficient

/-! ### thm:hidden -/

section Hidden

variable (hd : 3 ≤ d)
include hd

/-- `‖(U_t(k) - 1)a‖ ≤ |t| ‖K(k)a‖ = |t| D_k ‖ĵ‖`. -/
lemma norm_Uf_aK_sub_le (t k : ℝ) :
    ‖(tlB d).Uf t k (aK hd) - aK hd‖ ≤ |t| * (Dk k * ‖jK hd‖) := by
  have h := IsGen.norm_sub_le ((tlB d).uGroup_Uf k) (isGen_aHid hd k) t
  rwa [norm_smul, Complex.norm_I, one_mul, norm_smul, norm_ph_one_sub] at h

lemma norm_Uf_aK_sub_le_two (t k : ℝ) : ‖(tlB d).Uf t k (aK hd) - aK hd‖ ≤ 2 * ‖aK hd‖ := by
  calc ‖(tlB d).Uf t k (aK hd) - aK hd‖ ≤ ‖(tlB d).Uf t k (aK hd)‖ + ‖aK hd‖ := norm_sub_le _ _
    _ = 2 * ‖aK hd‖ := by rw [(tlB d).norm_Uf]; ring

/-- `V_σ(t)/t` on the Euler scale `k = ξ/t`. -/
lemma hidV_div_eq {t : ℝ} (ht : 0 < t) :
    hidV (d := d) t / t = (2 * Real.pi)⁻¹ * ∫ ξ in Set.Ioc (-(Real.pi * t)) (Real.pi * t),
      ‖(tlB d).Uf t (ξ / t) (aK hd) - aK hd‖ ^ 2 / (t * Dk (ξ / t)) ^ 2 := by
  have ht' := ht.ne'
  rw [hidV_eq hd, integral_brillouin_scale _ ht, mul_div_assoc, ← integral_div]
  refine congrArg (fun x => (2 * Real.pi)⁻¹ * x) ?_
  refine setIntegral_congr_fun measurableSet_Ioc fun ξ _ => ?_
  rcases eq_or_ne (Dk (ξ / t)) 0 with h | h
  · simp [h]
  · field_simp

/-- `V_σ(-t) = V_σ(t)`. -/
lemma hidV_neg (t : ℝ) : hidV (d := d) (-t) = hidV (d := d) t := by
  rw [hidV_eq hd, hidV_eq hd]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  have h1 : (tlB d).Uf t k ((tlB d).Uf (-t) k (aK hd)) = aK hd := by
    have := ugroup_neg_apply ((tlB d).uGroup_Uf k) (-t) (aK hd)
    rwa [neg_neg] at this
  have h2 : ‖(tlB d).Uf (-t) k (aK hd) - aK hd‖ = ‖(tlB d).Uf t k (aK hd) - aK hd‖ := by
    rw [← (tlB d).norm_Uf t k, map_sub, h1, norm_sub_rev]
  simp only [h2]

lemma measurable_hidN (t : ℝ) :
    Measurable fun ξ => ‖(tlB d).Uf t (ξ / t) (aK hd) - aK hd‖ ^ 2 :=
  ((((continuous_Uf_k (tlB d) t (aK hd)).comp (continuous_id.div_const t)).sub
    continuous_const).norm.pow 2).measurable

lemma tendsto_hidN (ξ : ℝ) :
    Tendsto (fun t => ‖(tlB d).Uf t (ξ / t) (aK hd) - aK hd‖ ^ 2) atTop
      (𝓝 (‖expOp (VE (tlB d)) ξ (aK hd) - aK hd‖ ^ 2)) :=
  (((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2).tendsto _).comp
    (euler_limit (tlB d) ξ (aK_mem_kerK0 hd))

lemma bound_hidN {t : ℝ} (ht : 0 < t) (ξ : ℝ) :
    0 ≤ ‖(tlB d).Uf t (ξ / t) (aK hd) - aK hd‖ ^ 2 ∧
      ‖(tlB d).Uf t (ξ / t) (aK hd) - aK hd‖ ^ 2 ≤ 4 * ‖aK hd‖ ^ 2 ∧
      ‖(tlB d).Uf t (ξ / t) (aK hd) - aK hd‖ ^ 2 ≤ ‖jK hd‖ ^ 2 * (t * Dk (ξ / t)) ^ 2 := by
  refine ⟨sq_nonneg _, ?_, ?_⟩
  · have := pow_le_pow_left₀ (norm_nonneg _) (norm_Uf_aK_sub_le_two hd t (ξ / t)) 2
    calc _ ≤ (2 * ‖aK hd‖) ^ 2 := this
      _ = 4 * ‖aK hd‖ ^ 2 := by ring
  · have := pow_le_pow_left₀ (norm_nonneg _) (norm_Uf_aK_sub_le hd t (ξ / t)) 2
    rw [abs_of_pos ht] at this
    calc _ ≤ (t * (Dk (ξ / t) * ‖jK hd‖)) ^ 2 := this
      _ = ‖jK hd‖ ^ 2 * (t * Dk (ξ / t)) ^ 2 := by ring

/-- **thm:hidden, asymptotics for `t → +∞`**. -/
theorem tendsto_hidV_atTop : Tendsto (fun t => hidV (d := d) t / t) atTop (𝓝 (dB hd)) := by
  obtain ⟨hGi, hlim⟩ := tendsto_window_Dk (A := 4 * ‖aK hd‖ ^ 2) (B := ‖jK hd‖ ^ 2)
    (by positivity) (by positivity) (measurable_hidN hd) (fun ξ _ => tendsto_hidN hd ξ)
    (fun t ht ξ _ => bound_hidN hd ht ξ)
  have hE := integral_euler_eq hd hGi
  have h := hlim.const_mul (2 * Real.pi)⁻¹
  rw [hE, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact (hidV_div_eq hd ht).symm

/-- **thm:hidden (asymptotics)**: `V_σ(t)/|t| → d_B` as `|t| → ∞`. -/
theorem tendsto_hidV : Tendsto (fun t => hidV (d := d) t / |t|) (cocompact ℝ) (𝓝 (dB hd)) := by
  rw [cocompact_eq_atBot_atTop]
  refine Tendsto.sup ?_ ?_
  · refine ((tendsto_hidV_atTop hd).comp tendsto_neg_atBot_atTop).congr' ?_
    filter_upwards [eventually_lt_atBot 0] with t ht
    simp only [Function.comp_apply, hidV_neg hd, abs_of_neg ht]
  · refine (tendsto_hidV_atTop hd).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [abs_of_pos ht]

/-- **thm:hidden (upper bound)**: `d_B ≤ ‖a‖ ‖ĵ‖ = 4√2(d-1)/d²`. -/
theorem dB_le : dB hd ≤ 4 * Real.sqrt 2 * ((d : ℝ) - 1) / (d : ℝ) ^ 2 := by
  obtain ⟨hi2, h2⟩ := integral_sq_muA_le hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd0 : (0 : ℝ) < d := by linarith
  have hα2 := norm_aK_sq hd
  have hβ2 := norm_jK_sq hd
  set α := ‖aK hd‖
  set β := ‖jK hd‖
  have hα : 0 < α := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h => ?_
    rw [← h] at hα2; have : (0 : ℝ) < 4 * ((d : ℝ) - 1) / (d : ℝ) ^ 2 := by positivity
    simp at hα2; linarith
  have hβ : 0 < β := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h => ?_
    rw [← h] at hβ2; have : (0 : ℝ) < 8 * ((d : ℝ) - 1) / (d : ℝ) ^ 2 := by positivity
    simp at hβ2; linarith
  set l := α / β with hl
  have hl0 : 0 < l := div_pos hα hβ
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
  have hR : Integrable (fun w : ℝ => (l * w ^ 2 + l⁻¹) / 2) (muA hd) :=
    ((hi2.const_mul l).add (integrable_const l⁻¹)).div_const 2
  have hint := integral_mono (integrable_abs_muA hd) hR hpt
  rw [integral_div, integral_add (hi2.const_mul l) (integrable_const _), integral_const_mul,
    integral_const, smul_eq_mul, muA_real_univ hd, ← hα2] at hint
  have hb : dB hd ≤ (l * β ^ 2 + l⁻¹ * α ^ 2) / 2 := by
    refine hint.trans ?_
    have := mul_le_mul_of_nonneg_left h2 hl0.le
    rw [mul_comm (α ^ 2) l⁻¹]
    linarith
  have hab : (l * β ^ 2 + l⁻¹ * α ^ 2) / 2 = α * β := by
    rw [hl]; field_simp; ring
  have hT : α * β = 4 * Real.sqrt 2 * ((d : ℝ) - 1) / (d : ℝ) ^ 2 := by
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow, hα2, hβ2, div_pow, mul_pow, mul_pow, hs]
    field_simp
    ring
  rw [hab, hT] at hb
  exact hb

/-- **thm:hidden (upper bound), in terms of `𝒟`**: `𝒟 ≤ 2√2(d-1)/(d-2)²`. -/
theorem diffCoef_le : diffCoef hd ≤ 2 * Real.sqrt 2 * ((d : ℝ) - 1) / ((d : ℝ) - 2) ^ 2 := by
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hv : vel d = ((d : ℝ) - 2) / d := by
    rw [vel]; field_simp
  have hv0 : 0 < 2 * vel d ^ 2 := by rw [hv]; have : (0 : ℝ) < (d - 2) / d := by
                                      apply div_pos <;> linarith
                                     positivity
  rw [diffCoef, div_le_iff₀ hv0]
  refine (dB_le hd).trans (le_of_eq ?_)
  rw [hv]
  have h2 : (d : ℝ) - 2 ≠ 0 := by linarith
  have h0 : (d : ℝ) ≠ 0 := by linarith
  field_simp
  ring

end Hidden

end Kpz.Singlet
