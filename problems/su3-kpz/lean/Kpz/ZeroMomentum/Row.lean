import Kpz.Fibre.Chain
import Kpz.ZeroMomentum.Split
import Kpz.Fibre.WardSym

/-!
# Current weight from an operator that commutes with the dynamics

Let `Φ` be a contraction on the fibre at wavevector `k` that commutes with the dynamics. Its
matrix element between the charge and the current, divided by `D_k`, bounds the current weight
from below: `Bond.row_bound` is kz:lem:split with the defect `‖e_k - Φ e_k‖` estimated from
`Re⟨e_k, Φ e_k⟩`. `Bond.row_limit` passes to wavevectors where `D_k = 0`, in particular to `k = 0`,
by the weak continuity of `k ↦ I_k`.

Both statements apply to every reflection-symmetric Hermitian bond with a conserved charge.
-/

noncomputable section

open Filter Topology Matrix MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal BoundedContinuousFunction

namespace Kpz.ZeroMomentum

lemma norm_sub_sq_le_of_contr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {e y : E} (he : ‖e‖ = 1) (hy : ‖y‖ ≤ 1) : ‖e - y‖ ^ 2 ≤ 2 - 2 * (⟪e, y⟫_ℂ).re := by
  have h := _root_.norm_sub_sq (𝕜 := ℂ) e y
  have hre : RCLike.re ⟪e, y⟫_ℂ = (⟪e, y⟫_ℂ).re := rfl
  rw [he, hre] at h
  have h2 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
  linarith

end Kpz.ZeroMomentum

namespace Kpz.Setting.Bond

open Kpz.Fibre Kpz.Rows Kpz.Setting Kpz.ZeroMomentum

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} (η : Bond d)

/-- Weak continuity of `I_k` in `k` (lem:measures-everywhere). -/
lemma continuous_integral_Ik (hc : η.Conserves q) (hqH : qᴴ = q) (hq0 : q ≠ 0)
    (hι : 0 < η.iota q) (f : ℝ →ᵇ ℝ) : Continuous fun k => ∫ ω, f ω ∂(η.Ik q k) := by
  have hcont := η.continuous_IkP hc hqH hq0 hι
  have h1 : Continuous fun k => η.iota q *
      ∫ ω, f ω ∂((η.IkP hc hqH hq0 hι k : ProbabilityMeasure ℝ) : Measure ℝ) :=
    continuous_const.mul (continuous_iff_continuousAt.2 fun k₀ =>
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 (hcont.tendsto k₀)) f)
  refine h1.congr fun k => ?_
  show η.iota q * ∫ ω, f ω ∂((ENNReal.ofReal (η.iota q))⁻¹ • η.Ik q k) = _
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hι.le, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hι.ne', one_mul]

/-- `⟨1_{[-h,h]}(K(k)) x_k, e_k⟩ = 0` when `D_k ≠ 0`. -/
lemma inner_Pk_Icc (hR : rv η.h = η.h) (hc : η.Conserves q) (hqH : qᴴ = q) (hq0 : q ≠ 0)
    (hq : trace q = 0) {k : ℝ} (hk : Dk k ≠ 0) (h : ℝ) :
    ⟪η.Pk k (Set.Icc (-h) h) (η.xk q k), ek q k⟫_ℂ = 0 := by
  have hS := η.specRes_Pk (d := d) k
  have hsm : hS.sm (ek q k) = η.Sk q k :=
    (hS.sm_eq_of_charFun (ek q k) (η.Sk q k)
      (fun t => by rw [η.charFun_Sk hq]; exact (η.inner_ek_Uf hq k t).symm)).symm
  refine hS.inner_proj_eq_zero (η.uGroup_Uf k) (c := ck k) ?_
    (η.tendsto_weak_deriv_ek hc hqH hq0 hq k) ?_ measurableSet_Icc ?_
  · rw [← norm_ne_zero_iff, norm_ck]; exact hk
  · rw [hsm]; exact Bond.Sk_symm hR hqH hq0 hq k
  · intro ω hω
    exact ⟨by linarith [hω.2], by linarith [hω.1]⟩

/-- If a contraction `Φ` on the fibre at `k` commutes with the dynamics, `D_k ≠ 0`,
`a D_k ≤ |⟨x_k, Φ e_k⟩|` and `2(1 - Re⟨e_k, Φ e_k⟩) ≤ (b D_k)²`, then
`a ≤ b I_k([-h,h])^{1/2} + ∫_{|ω|≥h} dI_k/|ω|` for every `h > 0`. -/
theorem row_bound (hR : rv η.h = η.h) (hc : η.Conserves q) (hqH : qᴴ = q) (hq0 : q ≠ 0)
    (hq : trace q = 0) {k : ℝ} (hk : Dk k ≠ 0) {Φ : Kf d →L[ℂ] Kf d} (hΦ : ‖Φ‖ ≤ 1)
    (hcomm : ∀ t, Φ * η.Uf t k = η.Uf t k * Φ) {a b : ℝ} (hb : 0 ≤ b)
    (ha : a * Dk k ≤ ‖⟪η.xk q k, Φ (ek q k)⟫_ℂ‖)
    (he : 2 * (1 - (⟪ek q k, Φ (ek q k)⟫_ℂ).re) ≤ (b * Dk k) ^ 2) {h : ℝ} (hh : 0 < h) :
    a ≤ b * Real.sqrt ((η.Ik q k (Set.Icc (-h) h)).toReal)
      + ∫ ω in {ω : ℝ | h ≤ |ω|}, |ω|⁻¹ ∂(η.Ik q k) := by
  have hsplit := (η.fibreData hc hq k).split (η.iota_nonneg hqH hq0) (η.Ik_univ hc hqH hq0 k)
    (Dk_nonneg k) (η.Sk_ward hc hqH hq0 hq k) Φ hΦ (fun B hB => η.Pk_comm k hcomm hB) hh
    (η.inner_Pk_Icc hR hc hqH hq0 hq hk h)
  have hD : 0 < Dk k := lt_of_le_of_ne (Dk_nonneg k) (Ne.symm hk)
  have hT : ‖Φ (ek q k)‖ ≤ 1 := by
    have := Φ.le_opNorm (ek q k)
    rw [norm_ek hqH hq0 hq, mul_one] at this
    exact this.trans hΦ
  have hd : ‖ek q k - Φ (ek q k)‖ ≤ b * Dk k := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    linarith [norm_sub_sq_le_of_contr (norm_ek hqH hq0 hq (k := k)) hT]
  haveI : IsFiniteMeasure (η.Ik q k) :=
    ⟨by rw [η.Ik_univ hc hqH hq0]; exact ENNReal.ofReal_lt_top⟩
  have hm : MeasurableSet {ω : ℝ | h ≤ |ω|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hint : IntegrableOn (fun ω : ℝ => |ω|⁻¹) {ω : ℝ | h ≤ |ω|} (η.Ik q k) :=
    (integrable_const h⁻¹).integrableOn.mono'
      (continuous_abs.measurable.inv.aestronglyMeasurable.restrict)
      ((ae_restrict_iff' hm).mpr (ae_of_all _ fun ω hω => by
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (abs_nonneg _))]
        exact inv_anti₀ hh hω))
  have hR' : ∫ ω in {ω : ℝ | h < |ω|}, |ω|⁻¹ ∂(η.Ik q k)
      ≤ ∫ ω in {ω : ℝ | h ≤ |ω|}, |ω|⁻¹ ∂(η.Ik q k) :=
    setIntegral_mono_set hint (ae_of_all _ fun ω => inv_nonneg.mpr (abs_nonneg ω))
      (Filter.Eventually.of_forall (fun ω (hω : h < |ω|) => (le_of_lt hω : h ≤ |ω|)))
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, Ψ = Real.sqrt ((η.Ik q k (Set.Icc (-h) h)).toReal) := ⟨_, rfl⟩
  have hΨ0 : 0 ≤ Ψ := by rw [hΨ]; exact Real.sqrt_nonneg _
  obtain ⟨T, hT'⟩ : ∃ T, T = ∫ ω in {ω : ℝ | h ≤ |ω|}, |ω|⁻¹ ∂(η.Ik q k) := ⟨_, rfl⟩
  rw [← hΨ] at hsplit ⊢
  rw [← hT'] at hR' ⊢
  have h1 : a * Dk k ≤ (b * Ψ + T) * Dk k := by
    calc a * Dk k ≤ Ψ * (b * Dk k) + Dk k * T :=
          ha.trans (hsplit.trans (add_le_add (mul_le_mul_of_nonneg_left hd hΨ0)
            (mul_le_mul_of_nonneg_left hR' hD.le)))
      _ = _ := by ring
  exact le_of_mul_le_mul_right h1 hD

/-- The inequality of `row_bound` passes to limits of wavevectors, when its coefficients are
continuous there. -/
theorem row_limit (hc : η.Conserves q) (hqH : qᴴ = q) (hq0 : q ≠ 0) (hι : 0 < η.iota q)
    {k₀ : ℝ} {a b : ℝ → ℝ} (ha : ContinuousAt a k₀) (hb : ContinuousAt b k₀) (hb0 : 0 ≤ b k₀)
    {h : ℝ} (hh : 0 < h)
    (hrow : ∀ᵐ k, a k ≤ b k * Real.sqrt ((η.Ik q k (Set.Icc (-h) h)).toReal)
      + ∫ ω in {ω : ℝ | h ≤ |ω|}, |ω|⁻¹ ∂(η.Ik q k)) :
    a k₀ ≤ b k₀ * Real.sqrt ((η.Ik q k₀ (Set.Icc (-h) h)).toReal)
      + ∫ ω in {ω : ℝ | h ≤ |ω|}, |ω|⁻¹ ∂(η.Ik q k₀) := by
  have hfin : ∀ k, IsFiniteMeasure (η.Ik q k) := fun k =>
    ⟨by rw [η.Ik_univ hc hqH hq0]; exact ENNReal.ofReal_lt_top⟩
  have hw : ∀ f : ℝ →ᵇ ℝ, Tendsto (fun k => ∫ ω, f ω ∂(η.Ik q k)) (𝓝 k₀)
      (𝓝 (∫ ω, f ω ∂(η.Ik q k₀))) := fun f =>
    (η.continuous_integral_Ik hc hqH hq0 hι f).tendsto k₀
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, Ψ = (η.Ik q k₀ (Set.Icc (-h) h)).toReal := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = ∫ ω in {ω : ℝ | h ≤ |ω|}, |ω|⁻¹ ∂(η.Ik q k₀) := ⟨_, rfl⟩
  rw [← hΨ, ← hT]
  have key : ∀ ε : ℝ, 0 < ε → a k₀ ≤ (b k₀ + ε) * Real.sqrt (Ψ + ε) + (T + ε) + ε := by
    intro ε hε
    have e1 := eventually_real_Icc_le hw h hε
    have e2 := eventually_setIntegral_inv_le hw hh hε
    have e3 := ha.eventually (lt_mem_nhds (show a k₀ - ε < a k₀ by linarith))
    have e4 := hb.eventually (gt_mem_nhds (show b k₀ < b k₀ + ε by linarith))
    obtain ⟨k, ⟨h1, h2, h3, h4⟩, h5⟩ := mem_closure_iff_nhds.mp
      (Measure.dense_of_ae hrow k₀) _ (e1.and (e2.and (e3.and e4)))
    rw [← hΨ] at h1
    rw [← hT] at h2
    have h6 : b k * Real.sqrt ((η.Ik q k (Set.Icc (-h) h)).toReal)
        ≤ (b k₀ + ε) * Real.sqrt (Ψ + ε) :=
      mul_le_mul h4.le (Real.sqrt_le_sqrt h1) (Real.sqrt_nonneg _) (by linarith)
    have h7 : a k ≤ _ := h5
    linarith
  have hcont : Continuous fun ε : ℝ => (b k₀ + ε) * Real.sqrt (Ψ + ε) + (T + ε) + ε := by
    fun_prop
  have hl := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [add_zero] at hl
  exact ge_of_tendsto hl (eventually_mem_nhdsWithin.mono fun ε hε => key ε hε)

end Kpz.Setting.Bond
