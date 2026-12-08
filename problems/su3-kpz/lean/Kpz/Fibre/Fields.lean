import Kpz.Fibre.Dynamics
import Kpz.Inputs.Spectral

/-!
# The fibre fields of `LFibre` for a general bond (sec:fibers, lem:ward)

For a Hermitian bond `η` conserving a Hermitian, traceless, nonzero charge `q`, at every real
`k`, on the fibre Hilbert space `𝒦_f` (`Kpz.Fibre.Kf d`):

* `Bond.Pk η k`: spectral projections of the fibre dynamics `t ↦ η.Uf t k` (in the manuscript
  `1_B(K(k))`), from the spectral theorem `Kpz.Inputs.spectral`; `Bond.specRes_Pk`.
* `Bond.Ik_eq`, `Bond.Sk_eq`: `I_k` and `S_k` are the spectral measures of the fibre dynamics
  in `x_k` and `e_k` (lem:measures-everywhere), at every `k`.
* `Bond.Pk_comm`: every bounded operator on `𝒦_f` commuting with the fibre dynamics commutes
  with every `P B`.
* `Bond.tendsto_weak_deriv_ek`: lem:ward in the fibre, `K(k) e_k = c_k x_k` in weak form,
  `⟨a, U_t(k) e_k - e_k⟩/t → (e^{-ik} - 1)⟨a, x_k⟩`.
* `Bond.hasDerivAt_Uf_ek`: lem:ward in the fibre, `K(k) e_k = c_k x_k`: `t ↦ U_t(k) e_k` has the
  derivative `(e^{-ik} - 1) x_k = i c_k x_k` at `0` in norm, for every `k` (the weak limit and
  `‖(U_t(k) e_k - e_k)/t‖² = ∫ (2 - 2cos ωt)/t² dS_k → ∫ ω² dS_k = D_k² ι = ‖c_k x_k‖²`).
* `Bond.ward_fib`: **the Ward part of prop:window** for every bounded `T` commuting
  with the fibre dynamics: `D_k ‖P[-v,v](x_k - T x_k)‖ ≤ v ‖e_k - T e_k‖`.
* `GenFibreData` and `Bond.fibreData`: the fields `x`, `e`, `P`, `P_adj`, `P_univ`, `P_inter`,
  `P_union`, `I_eq`, `S_eq` of `Kpz.LaxChain.LFibre`, at every `k`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

open Filter Topology Matrix MeasureTheory Kpz.Lax
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Fibre

open Kpz.Setting (Loc L0 integral_cos_eq_re_charFun integrable_cos)
open Kpz.Inputs (UGroup SpecRes)

variable {d : ℕ} [NeZero d]

/-- The fields of `Kpz.LaxChain.LFibre` that concern the spectral projections and the vectors
`x_k`, `e_k` alone, with the statements of `Kpz/LaxChain/Interface.lean`. -/
structure GenFibreData (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (I S : Measure ℝ) (x e : H) (P : Set ℝ → (H →L[ℂ] H)) : Prop where
  P_adj : ∀ B, MeasurableSet B → ContinuousLinearMap.adjoint (P B) = P B
  P_univ : P Set.univ = 1
  P_inter : ∀ A B, MeasurableSet A → MeasurableSet B → P (A ∩ B) = P A * P B
  P_union : ∀ A B, MeasurableSet A → MeasurableSet B → Disjoint A B → P (A ∪ B) = P A + P B
  /-- `I_k` is the spectral measure of `K(k)` in `x_k`. -/
  I_eq : ∀ B, MeasurableSet B → I B = ENNReal.ofReal (‖P B x‖ ^ 2)
  /-- `S_k` is the spectral measure of `K(k)` in `e_k`. -/
  S_eq : ∀ B, MeasurableSet B → S B = ENNReal.ofReal (‖P B e‖ ^ 2)

end Kpz.Fibre

namespace Kpz.Setting

open Kpz.Fibre Kpz.Rows

open Kpz.Inputs (UGroup SpecRes)

variable {d : ℕ} [NeZero d]

namespace Bond

variable (η : Bond d) {q : Matrix (Fin d) (Fin d) ℂ}

/-! ### Spectral projections of the fibre dynamics -/

/-- The spectral projections of the fibre dynamics at `k` (in the manuscript `1_B(K(k))`). -/
def Pk (k : ℝ) : Set ℝ → (Kf d →L[ℂ] Kf d) :=
  Classical.choose (Kpz.Inputs.spectral (fun t : ℝ => η.Uf t k) (η.uGroup_Uf k))

lemma specRes_Pk (k : ℝ) : SpecRes (fun t : ℝ => η.Uf t k) (η.Pk k) :=
  Classical.choose_spec (Kpz.Inputs.spectral (fun t : ℝ => η.Uf t k) (η.uGroup_Uf k))

/-- `I_k` is the spectral measure of the fibre dynamics in `x_k` (lem:measures-everywhere). -/
theorem Ik_eq (hc : η.Conserves q) (k : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    η.Ik q k B = ENNReal.ofReal (‖η.Pk k B (η.xk q k)‖ ^ 2) :=
  (η.specRes_Pk k).measure_eq (η.xk q k) (η.Ik q k)
    (fun t => by rw [η.charFun_Ik hc]; exact (η.inner_xk_Uf hc k t).symm) hB

/-- `S_k` is the spectral measure of the fibre dynamics in `e_k` (lem:measures-everywhere). -/
theorem Sk_eq (hq : trace q = 0) (k : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    η.Sk q k B = ENNReal.ofReal (‖η.Pk k B (ek q k)‖ ^ 2) :=
  (η.specRes_Pk k).measure_eq (ek q k) (η.Sk q k)
    (fun t => by rw [η.charFun_Sk hq]; exact (η.inner_ek_Uf hq k t).symm) hB

/-- An operator commuting with the fibre dynamics commutes with its spectral projections. -/
theorem Pk_comm (k : ℝ) {T : Kf d →L[ℂ] Kf d} (hT : ∀ t, T * η.Uf t k = η.Uf t k * T)
    {B : Set ℝ} (hB : MeasurableSet B) : T * η.Pk k B = η.Pk k B * T :=
  (η.specRes_Pk k).comm (η.uGroup_Uf k) hT hB

/-- **The spectral fields of `LFibre`** at every `k`. -/
theorem fibreData (hc : η.Conserves q) (hq : trace q = 0) (k : ℝ) :
    GenFibreData (Kf d) (η.Ik q k) (η.Sk q k) (η.xk q k) (ek q k) (η.Pk k) where
  P_adj := fun B hB => (η.specRes_Pk k).adj B hB
  P_univ := (η.specRes_Pk k).univ
  P_inter := fun A B hA hB => (η.specRes_Pk k).inter A B hA hB
  P_union := fun A B hA hB hAB => (η.specRes_Pk k).union hA hB hAB
  I_eq := fun B hB => η.Ik_eq hc k hB
  S_eq := fun B hB => η.Sk_eq hq k hB

/-! ### lem:ward in the fibre -/

/-- The fibre of `K e = i(𝗑 - 𝖲^{-1}𝗑)` at `k`. -/
lemma hasFib_Kev (hc : η.Conserves q) (k : ℝ) :
    HasFib k (η.Kfun (ev q))
      ((Complex.I • (η.xk q k - Kpz.Fibre.ph k (-1) • η.xk q k) : Kf d) : Hs d) := by
  rw [η.Kfun_ev hc]
  exact ((η.hasFib_xv hc k).sub ((η.hasFib_xv hc k).shift (-1))).smul Complex.I

/-- The derivative at `0` of `t ↦ ⟨a, U_t(k) e_k⟩` for the fibre `a` of a local vector. -/
lemma hasDerivAt_inner_Uf_ek (hc : η.Conserves q) (hq : trace q = 0) (k : ℝ) {A : Hs d}
    {a : Kf d} (hA : A ∈ L0 d) (ha : HasFib k A (a : Hs d)) :
    HasDerivAt (fun t : ℝ => ⟪a, η.Uf t k (ek q k)⟫_ℂ) (ck k * ⟪a, η.xk q k⟫_ℂ) 0 := by
  have hev := ev_mem_L0 (d := d) hq
  have e : (fun t : ℝ => ⟪a, η.Uf t k (ek q k)⟫_ℂ) = fun t => η.phi A (ev q) k t := by
    funext t
    exact η.inner_Uf hA hev.1 ha (hasFib_ev hq k) t
  rw [e]
  have h := η.hasDerivAt_phi_right hA hev.1 k 0
  have e2 : Complex.I * η.phi A (η.Kfun (ev q)) k 0 = ck k * ⟪a, η.xk q k⟫_ℂ := by
    rw [← η.inner_Uf hA (η.Kfun_mem_Loc hev.1) ha (η.hasFib_Kev hc k) 0, η.Uf_zero,
      ContinuousLinearMap.one_apply, inner_smul_right (𝕜 := ℂ) a _ _,
      inner_sub_right (𝕜 := ℂ) a _ _, inner_smul_right (𝕜 := ℂ) a _ _, ph_eq]
    unfold ck
    linear_combination (⟪a, η.xk q k⟫_ℂ - Kpz.Setting.ph k 1 * ⟪a, η.xk q k⟫_ℂ) * Complex.I_mul_I
  rwa [e2] at h

/-- `‖U_t(k) e_k - e_k‖² ≤ (4ι + 1) t²`. -/
lemma norm_Uf_ek_sub_sq_le (hc : η.Conserves q) (hqH : qᴴ = q) (hq0 : q ≠ 0)
    (hq : trace q = 0) (k t : ℝ) :
    ‖η.Uf t k (ek q k) - ek q k‖ ^ 2 ≤ (4 * η.iota q + 1) * t ^ 2 := by
  haveI := η.Sk_prob hqH hq0 hq k
  rw [norm_sub_sq_of_norm_eq (η.norm_Uf t k (ek q k)), norm_ek hqH hq0 hq, η.inner_ek_Uf hq,
    ← η.charFun_Sk hq, ← integral_cos_eq_re_charFun]
  have hsq : Integrable (fun ω : ℝ => ω ^ 2) (η.Sk q k) :=
    integrable_sq_of_lintegral (η.Sk_ward' hc hqH hq0 hq k).1
  have h1 : ∫ ω, (2 - 2 * Real.cos (ω * t)) ∂(η.Sk q k) ≤ ∫ ω, t ^ 2 * ω ^ 2 ∂(η.Sk q k) := by
    refine integral_mono ((integrable_const _).sub ((integrable_cos t).const_mul 2))
      (hsq.const_mul _) fun ω => ?_
    have := Real.one_sub_sq_div_two_le_cos (x := ω * t)
    show 2 - 2 * Real.cos (ω * t) ≤ t ^ 2 * ω ^ 2
    nlinarith
  rw [integral_sub (integrable_const _) ((integrable_cos t).const_mul 2), integral_const,
    integral_const_mul, integral_const_mul] at h1
  simp only [probReal_univ, smul_eq_mul, one_mul] at h1
  have h2 := η.Sk_integral_sq_le hc hqH hq0 hq k
  nlinarith [sq_nonneg t]

/-- **lem:ward in the fibre, weak form**: for every `a ∈ 𝒦_f`,
`⟨a, U_t(k) e_k - e_k⟩ / t → (e^{-ik} - 1) ⟨a, x_k⟩` as `t → 0`. -/
theorem tendsto_weak_deriv_ek (hc : η.Conserves q) (hqH : qᴴ = q) (hq0 : q ≠ 0)
    (hq : trace q = 0) (k : ℝ) (a : Kf d) :
    Tendsto (fun t : ℝ => ⟪a, η.Uf t k (ek q k) - ek q k⟫_ℂ / t) (𝓝[≠] 0)
      (𝓝 (ck k * ⟪a, η.xk q k⟫_ℂ)) := by
  set C : ℝ := 4 * η.iota q + 1 with hCdef
  have hC : 0 ≤ C := by have := η.iota_nonneg hqH hq0; positivity
  obtain ⟨w, hw⟩ : ∃ w : ℝ → Kf d,
      w = fun t : ℝ => ((t : ℂ)⁻¹) • (η.Uf t k (ek q k) - ek q k) := ⟨_, rfl⟩
  have hbd : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖w t‖ ≤ Real.sqrt C := by
    refine eventually_nhdsWithin_of_forall fun t ht => ?_
    have h1 := η.norm_Uf_ek_sub_sq_le hc hqH hq0 hq k t
    have h2 : ‖η.Uf t k (ek q k) - ek q k‖ ≤ Real.sqrt C * |t| := by
      have h3 : ‖η.Uf t k (ek q k) - ek q k‖ ^ 2 ≤ (Real.sqrt C * |t|) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hC, sq_abs]; exact h1
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h3
    rw [hw]
    show ‖((t : ℂ)⁻¹) • (η.Uf t k (ek q k) - ek q k)‖ ≤ Real.sqrt C
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      inv_mul_le_iff₀ (abs_pos.2 ht), mul_comm]
    exact h2
  have hD : ∀ a ∈ {a : Kf d | (a : Hs d) ∈ L0 d},
      Tendsto (fun t => ⟪a, w t⟫_ℂ) (𝓝[≠] 0) (𝓝 ⟪a, ck k • η.xk q k⟫_ℂ) := by
    intro a ha
    have hd := η.hasDerivAt_inner_Uf_ek hc hq k ha (hasFib_self k a.2)
    have hs := hasDerivAt_iff_tendsto_slope.1 hd
    rw [inner_smul_right (𝕜 := ℂ) a _ _]
    refine hs.congr fun t => ?_
    rw [hw]
    show slope (fun t : ℝ => ⟪a, η.Uf t k (ek q k)⟫_ℂ) 0 t
      = ⟪a, ((t : ℂ)⁻¹) • (η.Uf t k (ek q k) - ek q k)⟫_ℂ
    rw [slope_def_module, inner_smul_right (𝕜 := ℂ) a _ _, inner_sub_right (𝕜 := ℂ) a _ _,
      η.Uf_zero, ContinuousLinearMap.one_apply, sub_zero, Complex.real_smul]
    push_cast; ring
  have h := tendsto_inner_of_dense hbd dense_local_Kf hD a
  rw [inner_smul_right (𝕜 := ℂ) a _ _] at h
  refine h.congr fun t => ?_
  rw [hw]
  show ⟪a, ((t : ℂ)⁻¹) • (η.Uf t k (ek q k) - ek q k)⟫_ℂ = _
  rw [inner_smul_right (𝕜 := ℂ) a _ _]; ring

/-- `(2 - 2 cos(ωt))/t² → ω²` as `t → 0`. -/
private lemma tendsto_two_sub_cos_div_sq (ω : ℝ) :
    Tendsto (fun t : ℝ => (2 - 2 * Real.cos (ω * t)) / t ^ 2) (𝓝[≠] 0) (𝓝 (ω ^ 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun t : ℝ => 5 / 48 * ω ^ 4 * t ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => 5 / 48 * ω ^ 4 * t ^ 2) (𝓝 0) (𝓝 (5 / 48 * ω ^ 4 * 0 ^ 2)) :=
      ((continuous_const.mul (continuous_pow 2)).tendsto 0)
    simpa using this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ hlim
  have hsmall : ∀ᶠ t in 𝓝[≠] (0:ℝ), |ω * t| ≤ 1 := by
    have h := ((continuous_const.mul continuous_id).abs.tendsto (0:ℝ)).eventually
      (ge_mem_nhds (by simp : |ω * (0:ℝ)| < 1))
    exact eventually_nhdsWithin_of_eventually_nhds (h.mono fun t ht => ht)
  filter_upwards [hsmall, self_mem_nhdsWithin] with t ht ht0
  have ht0' : t ≠ 0 := ht0
  have hb := Real.cos_bound ht
  have ht2 : 0 < t ^ 2 := by positivity
  rw [Real.norm_eq_abs]
  have e : (2 - 2 * Real.cos (ω * t)) / t ^ 2 - ω ^ 2
      = -2 * (Real.cos (ω * t) - (1 - (ω * t) ^ 2 / 2)) / t ^ 2 := by
    field_simp; ring
  rw [e, abs_div, abs_mul, abs_of_pos ht2, div_le_iff₀ ht2]
  have h4 : |ω * t| ^ 4 = ω ^ 4 * t ^ 4 := by
    rw [abs_mul, mul_pow, pow_abs, pow_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  calc |(-2 : ℝ)| * |Real.cos (ω * t) - (1 - (ω * t) ^ 2 / 2)|
      ≤ 2 * (|ω * t| ^ 4 * (5 / 96)) := by
        rw [show |(-2 : ℝ)| = 2 by norm_num]; exact mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = 5 / 48 * ω ^ 4 * t ^ 2 * t ^ 2 := by rw [h4]; ring

/-- **lem:ward in the fibre**: `t ↦ U_t(k) e_k` is differentiable at `0` in norm, with derivative
`(e^{-ik} - 1) x_k = i c_k x_k`; that is, `e_k` lies in the domain of the generator `K(k)` of
`U_t(k) = e^{itK(k)}` and `K(k) e_k = c_k x_k`, for every `k`. -/
theorem hasDerivAt_Uf_ek (hc : η.Conserves q) (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0)
    (k : ℝ) : HasDerivAt (fun t : ℝ => η.Uf t k (ek q k)) (ck k • η.xk q k) 0 := by
  have := η.Sk_prob hqH hq0 hq k
  set v : Kf d := ck k • η.xk q k with hv
  set w : ℝ → Kf d := fun t => ((t : ℂ)⁻¹) • (η.Uf t k (ek q k) - ek q k) with hw
  have hι := η.iota_nonneg hqH hq0
  have hvn : ‖v‖ ^ 2 = Dk k ^ 2 * η.iota q := by
    rw [hv, norm_smul, mul_pow, norm_ck, η.norm_xk_sq hc hqH hq0]
  have hsq : Integrable (fun ω : ℝ => ω ^ 2) (η.Sk q k) :=
    integrable_sq_of_lintegral (η.Sk_ward' hc hqH hq0 hq k).1
  have hint : ∫ ω, ω ^ 2 ∂(η.Sk q k) = Dk k ^ 2 * η.iota q := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => sq_nonneg ω)
      (Continuous.aestronglyMeasurable (by fun_prop)), η.Sk_lintegral_sq hc hqH hq0 hq,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal hι]
  have hwn : ∀ t : ℝ, t ≠ 0 →
      ‖w t‖ ^ 2 = ∫ ω, (2 - 2 * Real.cos (ω * t)) / t ^ 2 ∂(η.Sk q k) := by
    intro t ht
    have h0 : ‖η.Uf t k (ek q k) - ek q k‖ ^ 2 = 2 - 2 * ∫ ω, Real.cos (ω * t) ∂(η.Sk q k) := by
      rw [norm_sub_sq_of_norm_eq (η.norm_Uf t k (ek q k)), norm_ek hqH hq0 hq, η.inner_ek_Uf hq,
        ← η.charFun_Sk hq, ← integral_cos_eq_re_charFun]
      ring
    have h1 : ∫ ω, (2 - 2 * Real.cos (ω * t)) / t ^ 2 ∂(η.Sk q k)
        = (2 - 2 * ∫ ω, Real.cos (ω * t) ∂(η.Sk q k)) / t ^ 2 := by
      rw [integral_div, integral_sub (integrable_const _) ((integrable_cos t).const_mul 2),
        integral_const, integral_const_mul]
      simp only [probReal_univ, smul_eq_mul, one_mul]
    rw [h1, ← h0, hw]
    simp only
    rw [norm_smul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs]
    field_simp
  -- the norms converge
  have hN : Tendsto (fun t => ‖w t‖ ^ 2) (𝓝[≠] 0) (𝓝 (‖v‖ ^ 2)) := by
    rw [hvn, ← hint]
    have hD := tendsto_integral_filter_of_dominated_convergence (μ := η.Sk q k)
      (l := 𝓝[≠] (0:ℝ)) (F := fun t ω => (2 - 2 * Real.cos (ω * t)) / t ^ 2)
      (f := fun ω => ω ^ 2) (fun ω => ω ^ 2)
      (Eventually.of_forall fun t => (Continuous.aestronglyMeasurable (by fun_prop)))
      (Eventually.of_forall fun t => ae_of_all _ fun ω => by
        have h1 := Real.one_sub_sq_div_two_le_cos (x := ω * t)
        have h2 := Real.cos_le_one (ω * t)
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) (sq_nonneg t))]
        rcases eq_or_ne t 0 with rfl | ht
        · simpa using sq_nonneg ω
        · rw [div_le_iff₀ (by positivity)]; nlinarith)
      hsq (ae_of_all _ fun ω => tendsto_two_sub_cos_div_sq ω)
    refine hD.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hwn t ht).symm
  -- the inner products converge
  have hI : Tendsto (fun t => (⟪w t, v⟫_ℂ).re) (𝓝[≠] 0) (𝓝 (‖v‖ ^ 2)) := by
    have h := η.tendsto_weak_deriv_ek hc hqH hq0 hq k v
    have e : ck k * ⟪v, η.xk q k⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [hv, inner_smul_left (𝕜 := ℂ) (η.xk q k) (η.xk q k) (ck k), ← mul_assoc, Complex.mul_conj,
        inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (η.xk q k), norm_smul, mul_pow, Complex.normSq_eq_norm_sq]
      push_cast; rfl
    rw [e] at h
    have h' := (Complex.continuous_re.tendsto _).comp h
    simp only [Complex.ofReal_re] at h'
    refine h'.congr fun t => ?_
    simp only [Function.comp_apply, hw]
    rw [← inner_conj_symm (𝕜 := ℂ) (((t : ℂ))⁻¹ • (η.Uf t k (ek q k) - ek q k)) v, Complex.conj_re,
      inner_smul_right (𝕜 := ℂ) v (η.Uf t k (ek q k) - ek q k) ((t : ℂ)⁻¹), div_eq_inv_mul]
  -- hence `‖w t - v‖ → 0`
  have hS : Tendsto (fun t => ‖w t - v‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have := (hN.sub (hI.const_mul 2)).add (tendsto_const_nhds (x := ‖v‖ ^ 2))
    rw [show ‖v‖ ^ 2 - 2 * ‖v‖ ^ 2 + ‖v‖ ^ 2 = 0 by ring] at this
    refine this.congr fun t => ?_
    rw [@norm_sub_sq ℂ]; rfl
  have hS' : Tendsto (fun t => ‖w t - v‖) (𝓝[≠] 0) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hS
    rw [Real.sqrt_zero] at this
    refine this.congr fun t => ?_
    simp only [Function.comp_apply]
    exact Real.sqrt_sq (norm_nonneg _)
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  refine hS'.congr fun t => ?_
  rw [slope_def_module, η.Uf_zero, ContinuousLinearMap.one_apply, sub_zero, hw]
  simp only
  rw [← Complex.ofReal_inv]
  rfl

/-- **The Ward part of prop:window**, for every bounded `T` on `𝒦_f` commuting with
the fibre dynamics and every spectral resolution `P` of it:
`D_k ‖P[-v,v](x_k - T x_k)‖ ≤ v ‖e_k - T e_k‖`. -/
theorem ward_fib (hc : η.Conserves q) (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) {k : ℝ}
    {P : Set ℝ → (Kf d →L[ℂ] Kf d)} (hS : SpecRes (fun t : ℝ => η.Uf t k) P)
    {T : Kf d →L[ℂ] Kf d} (hT : ∀ t, T * η.Uf t k = η.Uf t k * T) {v : ℝ} (hv : 0 ≤ v) :
    Dk k * ‖P (Set.Icc (-v) v) (η.xk q k - T (η.xk q k))‖ ≤ v * ‖ek q k - T (ek q k)‖ := by
  have h := hS.ward (η.uGroup_Uf k) (T := T) hT (η.tendsto_weak_deriv_ek hc hqH hq0 hq k) hv
  rwa [norm_ck] at h

end Bond

end Kpz.Setting
