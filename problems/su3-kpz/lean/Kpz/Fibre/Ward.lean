import Kpz.Fibre.Measures
import Kpz.Fibre.SwapWard

/-!
# The Ward identity for a general bond (lem:ward)

For a Hermitian bond `η` conserving a Hermitian, traceless, nonzero charge `q`:
`-∂_t² φ^{e,e}_k = φ^{Ke,Ke}_k = D_k² φ^{𝗑,𝗑}_k` (`Bond.phi_Kev`, from lem:charge-current (i)
in the form `K e = i(𝗑 - 𝖲^{-1}𝗑)`). With the bond-independent second-moment theorem
`Kpz.Fibre.charFun_withDensity_sq` this gives

* `Bond.Sk_ward`: `ω² dS_k = D_k² dI_k` for every `k` (eq:ward);
* `Bond.Sk_integral_sq_le`: `∫ ω² dS_k = ι D_k² ≤ 4ι + 1`, uniformly in `k`;
* `Bond.Sk_m1_cont`: `k ↦ ∫ |ω| dS_k` is continuous (proof of thm:floor).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

open Matrix Filter Topology MeasureTheory Kpz.Lax
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace Kpz.Setting

open Kpz.Rows

open Kpz.Fibre (ev_mem_L0 charFun_smul' charFun_withDensity_sq integrable_sq_of_lintegral
  integrable_abs_of_lintegral Dk_sq Dk_sq_le ph_factor)

variable {d : ℕ} [NeZero d]

namespace Bond

variable (η : Bond d) {q : Matrix (Fin d) (Fin d) ℂ}

/-- `K e = i(𝗑 - 𝖲^{-1}𝗑)`: lem:charge-current (i) at `x = 0`, normalized. -/
lemma Kfun_ev (hc : η.Conserves q) :
    η.Kfun (ev q) = Complex.I • (η.xv q - Sh (-1) (η.xv q)) := by
  unfold ev
  rw [η.Kfun_smul (mem_Loc_of_mem (qv_mem (q := q) 0)), η.Kfun_qv hc, xv_eq, map_smul, Sh_jv,
    zero_add, zero_sub]
  module

lemma Kfun_ev_mem_L0 (hc : η.Conserves q) : η.Kfun (ev q) ∈ L0 d := by
  rw [η.Kfun_ev hc]
  exact Submodule.smul_mem _ _
    (Submodule.sub_mem _ (η.xv_mem_L0 hc) (Sh_mem_L0 (η.xv_mem_L0 hc) (-1)))

/-- `φ^{Ke,Ke}_k = D_k² φ^{𝗑,𝗑}_k`. -/
lemma phi_Kev (hc : η.Conserves q) (k t : ℝ) : η.phi (η.Kfun (ev q)) (η.Kfun (ev q)) k t
    = ((Dk k ^ 2 : ℝ) : ℂ) * η.phi (η.xv q) (η.xv q) k t := by
  have hX : η.xv q ∈ L0 d := η.xv_mem_L0 hc
  have hY : (-1 : ℂ) • Sh (-1) (η.xv q) ∈ L0 d := Submodule.smul_mem _ _ (Sh_mem_L0 hX (-1))
  have e : η.xv q - Sh (-1) (η.xv q) = η.xv q + (-1 : ℂ) • Sh (-1) (η.xv q) := by
    rw [neg_one_smul, sub_eq_add_neg]
  rw [η.Kfun_ev hc, phi_smul_right, phi_smul_left, Complex.conj_I, ← mul_assoc, mul_neg,
    Complex.I_mul_I, neg_neg, one_mul, e, η.phi_add_right (Submodule.add_mem _ hX hY) hX.1 hY.1,
    η.phi_add_left hX hY hX.1, η.phi_add_left hX hY hY.1]
  simp only [phi_smul_right, phi_smul_left, phi_Sh_right, phi_Sh_left, map_neg, map_one]
  linear_combination (η.phi (η.xv q) (η.xv q) k t) * ph_factor k

lemma hasDerivAt_charFun_Sk (hq : trace q = 0) (k t : ℝ) :
    HasDerivAt (charFun (η.Sk q k)) (Complex.I * η.phi (ev q) (η.Kfun (ev q)) k t) t := by
  have e : charFun (η.Sk q k) = fun t => η.phi (ev q) (ev q) k t :=
    funext fun t => η.charFun_Sk hq k t
  rw [e]; exact η.hasDerivAt_phi_right (ev_mem_L0 hq) (ev_mem_L0 hq).1 k t

/-- **eq:ward**: `ω² dS_k = D_k² dI_k` for every `k`, with the finiteness of the second
moment of `S_k`. -/
theorem Sk_ward' (hc : η.Conserves q) (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0)
    (k : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (ω ^ 2) ∂(η.Sk q k) ≠ ∞ ∧
      (η.Sk q k).withDensity (fun ω => ENNReal.ofReal (ω ^ 2))
        = ENNReal.ofReal (Dk k ^ 2) • η.Ik q k := by
  have h1 := fun t => η.hasDerivAt_charFun_Sk hq k t
  have h2 : ∀ t, HasDerivAt (fun t => Complex.I * η.phi (ev q) (η.Kfun (ev q)) k t)
      (Complex.I * (Complex.I * η.phi (η.Kfun (ev q)) (η.Kfun (ev q)) k t)) t := fun t =>
    (η.hasDerivAt_phi_left (ev_mem_L0 hq) (η.Kfun_ev_mem_L0 hc) (η.Kfun_ev_mem_L0 hc).1 k
      t).const_mul Complex.I
  have hval : ∀ t, Complex.I * (Complex.I * η.phi (η.Kfun (ev q)) (η.Kfun (ev q)) k t)
      = -(((Dk k ^ 2 : ℝ) : ℂ) * charFun (η.Ik q k) t) := by
    intro t; rw [η.phi_Kev hc, η.charFun_Ik hc, ← mul_assoc, Complex.I_mul_I]; ring
  have hM : ∀ t, ‖Complex.I * (Complex.I * η.phi (η.Kfun (ev q)) (η.Kfun (ev q)) k t)‖
      ≤ Dk k ^ 2 * η.iota q := by
    intro t
    rw [hval, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    refine (norm_charFun_le t).trans ?_
    rw [measureReal_def, η.Ik_univ hc hqH hq0, ENNReal.toReal_ofReal (η.iota_nonneg hqH hq0)]
  obtain ⟨hfin, hch⟩ := charFun_withDensity_sq
    (φ₁ := fun t => Complex.I * η.phi (ev q) (η.Kfun (ev q)) k t)
    (φ₂ := fun t => Complex.I * (Complex.I * η.phi (η.Kfun (ev q)) (η.Kfun (ev q)) k t)) h1 h2 hM
  refine ⟨hfin, ?_⟩
  haveI := isFiniteMeasure_withDensity hfin
  haveI : IsFiniteMeasure (ENNReal.ofReal (Dk k ^ 2) • η.Ik q k) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  apply Measure.ext_of_charFun
  funext t
  rw [hch, hval, neg_neg, charFun_smul', ENNReal.toReal_ofReal (sq_nonneg _)]

/-- **eq:ward**: `ω² dS_k = D_k² dI_k` for every `k`. -/
theorem Sk_ward (hc : η.Conserves q) (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (k : ℝ) :
    (η.Sk q k).withDensity (fun ω => ENNReal.ofReal (ω ^ 2))
      = ENNReal.ofReal (Dk k ^ 2) • η.Ik q k := (η.Sk_ward' hc hqH hq0 hq k).2

lemma Sk_lintegral_sq (hc : η.Conserves q) (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0)
    (k : ℝ) : ∫⁻ ω, ENNReal.ofReal (ω ^ 2) ∂(η.Sk q k)
      = ENNReal.ofReal (Dk k ^ 2) * ENNReal.ofReal (η.iota q) := by
  have h2 := congrArg (fun m : Measure ℝ => m Set.univ) (η.Sk_ward hc hqH hq0 hq k)
  simp only [Measure.smul_apply, smul_eq_mul] at h2
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    η.Ik_univ hc hqH hq0] at h2
  exact h2

/-- `∫ ω² dS_k = ι D_k² ≤ 4ι + 1`, uniformly in `k`. -/
lemma Sk_integral_sq_le (hc : η.Conserves q) (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0)
    (k : ℝ) : ∫ ω, ω ^ 2 ∂(η.Sk q k) ≤ 4 * η.iota q + 1 := by
  have hι := η.iota_nonneg hqH hq0
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => sq_nonneg ω)
    (Continuous.aestronglyMeasurable (by fun_prop)), η.Sk_lintegral_sq hc hqH hq0 hq,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal hι]
  nlinarith [Dk_sq_le k]

/-- **Continuity of `m_1`** (proof of thm:floor): `k ↦ ∫ |ω| dS_k` is continuous. -/
theorem Sk_m1_cont (hc : η.Conserves q) (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) :
    Continuous fun k => m1 (η.Sk q k) := by
  have hfin := fun k => (η.Sk_ward' hc hqH hq0 hq k).1
  set C : ℝ := 4 * η.iota q + 1 with hCdef
  have hC : 0 < C := by have := η.iota_nonneg hqH hq0; positivity
  have htrunc : ∀ R : ℝ, 0 < R → ∀ k,
      |m1 (η.Sk q k) - ∫ ω, min |ω| R ∂(η.Sk q k)| ≤ C / R := by
    intro R hR k
    have hab := integrable_abs_of_lintegral (hfin k)
    have hsq := integrable_sq_of_lintegral (hfin k)
    have hmin : Integrable (fun ω : ℝ => min |ω| R) (η.Sk q k) :=
      Integrable.mono' hab (Continuous.aestronglyMeasurable (continuous_abs.min continuous_const))
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg ω) hR.le)]
          exact min_le_left _ _)
    unfold m1
    rw [← integral_sub hab hmin]
    have hpt : ∀ ω : ℝ, 0 ≤ |ω| - min |ω| R ∧ |ω| - min |ω| R ≤ ω ^ 2 / R := by
      intro ω
      refine ⟨sub_nonneg.2 (min_le_left _ _), ?_⟩
      rcases le_total |ω| R with h | h
      · rw [min_eq_left h, sub_self]; positivity
      · rw [min_eq_right h, le_div_iff₀ hR, ← sq_abs ω]
        nlinarith [mul_le_mul_of_nonneg_left h (abs_nonneg ω), sq_nonneg R, abs_nonneg ω]
    rw [abs_of_nonneg (integral_nonneg fun ω => (hpt ω).1)]
    calc ∫ ω, (|ω| - min |ω| R) ∂(η.Sk q k) ≤ ∫ ω, ω ^ 2 / R ∂(η.Sk q k) :=
          integral_mono (hab.sub hmin) (hsq.div_const R) fun ω => (hpt ω).2
      _ = (∫ ω, ω ^ 2 ∂(η.Sk q k)) / R := integral_div R _
      _ ≤ C / R := by
          have := η.Sk_integral_sq_le hc hqH hq0 hq k
          gcongr
  have hcont : ∀ R : ℝ, 0 < R → Continuous fun k => ∫ ω, min |ω| R ∂(η.Sk q k) := by
    intro R hR
    let f : BoundedContinuousFunction ℝ ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup (fun ω : ℝ => min |ω| R)
        (continuous_abs.min continuous_const) R (fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg ω) hR.le)]
          exact min_le_right _ _)
    refine continuous_iff_continuousAt.2 fun k => ?_
    have hw := (η.continuous_SkP hqH hq0 hq).tendsto k
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hw) f
  rw [Metric.continuous_iff]
  intro b ε hε
  have hR : (0 : ℝ) < 4 * C / ε := by positivity
  obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 (hcont (4 * C / ε) hR) b (ε / 4) (by positivity)
  refine ⟨δ, hδ, fun a ha => ?_⟩
  have h0 := h a ha
  have h1 := htrunc (4 * C / ε) hR a
  have h2 := htrunc (4 * C / ε) hR b
  have e : C / (4 * C / ε) = ε / 4 := by field_simp
  rw [e] at h1 h2
  rw [Real.dist_eq] at h0 ⊢
  rw [abs_le] at h1 h2
  rw [abs_lt] at h0 ⊢
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

end Bond

end Kpz.Setting
