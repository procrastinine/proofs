import Kpz.Fibre.Spectral
import Kpz.LaxChain.Spreading
import Kpz.ZeroMomentum.TwoSided

/-!
# The split inequality and the tools for the passage to `k = 0`

Abstract statements used in `Kpz/ZeroMomentum/Swap.lean` to construct `Kpz.ZeroMomentum.ChainZero`.

* `Kpz.Fibre.GenFibreData.split`: **kz:lem:split** at a fibre, for a contraction `Φ` commuting
  with the spectral projections:
  `|⟨x, Φe⟩| ≤ I([-h,h])^{1/2} ‖(1-Φ)e‖ + D ∫_{|ω|>h} dI/|ω|`,
  given the Ward identity `ω² dS = D² dI` and `⟨1_{[-h,h]}(K) x, e⟩ = 0`.  The manuscript proves
  the last identity from `x = c⁻¹Ke` and the symmetry of `S`
  (`⟨x,e⟩ = 0` and `⟨K(1-E)e, e⟩ = ∫_{|ω|>h} ω dS = 0`); here it is
  `Kpz.Inputs.SpecRes.inner_proj_eq_zero`.  As in `Kpz/LaxChain/FloorAbstract.lean`, the complex measure
  `σ` of the manuscript is replaced by the finitely additive set function
  `σ(B) = ⟨x, Φ 1_B(K) e⟩`: on a set `B` where `|ω| ≥ M` the Ward identity gives
  `|σ(B)| ≤ D I(B)/M` (`sig_far`); summing over the shells `h + jδ < |ω| ≤ h + (j+1)δ` and
  letting `δ → 0` gives `|σ(|ω| > h)| ≤ D ∫_{|ω|>h} dI/|ω|` (`sig_far_le`).
* `Kpz.Inputs.SpecRes.inner_proj_eq_zero`: if the weak derivative of `V_t e` at `t = 0` is `c x`,
  `c ≠ 0`, and the spectral measure of `e` is symmetric, then `⟨1_B(K) x, e⟩ = 0` for every
  symmetric Borel set `B`.
* `Kpz.ZeroMomentum.eventually_integral_le_add`: the portmanteau inequality of the introduction of kz:sec for a bounded
  nonnegative function that is a pointwise limit of bounded continuous functions from above;
  `eventually_real_Icc_le` and `eventually_setIntegral_inv_le` are the two cases used
  (`1_{[-h,h]}` and `|ω|⁻¹ 1_{|ω| ≥ h}`).
* `Kpz.ZeroMomentum.continuous_kernT`, `Kpz.Chain.one_sub_Ckt_eq_kern`
  (`1 - C(k,t) = (D_k²/2) ∫ κ_t dI_k`, lem:current-moments(v) as quoted in the introduction of kz:sec) and
  `Kpz.Chain.X2_eq_of_tendsto` (eq:X2-current-measure, from the weak continuity of
  `I_k` at `k = 0`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate ENNReal BoundedContinuousFunction

namespace Kpz.ZeroMomentum

/-- For `h ≤ a < w ≤ a + δ`: `1/a - δ/h² ≤ 1/w`. -/
lemma inv_sub_le {h a δ w : ℝ} (hh : 0 < h) (hah : h ≤ a) (hδ : 0 < δ) (h1 : a < w)
    (h2 : w ≤ a + δ) : a⁻¹ - δ / h ^ 2 ≤ w⁻¹ := by
  have ha : 0 < a := lt_of_lt_of_le hh hah
  have h4 : (a + δ)⁻¹ ≤ w⁻¹ := inv_anti₀ (by linarith) h2
  have h5 : a⁻¹ - δ / h ^ 2 ≤ (a + δ)⁻¹ := by
    rw [sub_le_iff_le_add, ← one_div, ← one_div, div_add_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ ha (by positivity)]
    have h6 : h ^ 2 ≤ a * (a + δ) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hah) (by linarith : (0 : ℝ) ≤ a + h), mul_pos ha hδ]
    nlinarith [mul_le_mul_of_nonneg_left h6 hδ.le]
  exact h5.trans h4

end Kpz.ZeroMomentum

namespace Kpz

open Kpz.ZeroMomentum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Fibre.GenFibreData

variable {ι : ℝ} {I S : Measure ℝ} {x e : H} {P : Set ℝ → (H →L[ℂ] H)}
  (F : GenFibreData H I S x e P)

include F

/-- On a set where `|ω| ≥ M > 0`: `|σ(B)| ≤ D I(B)/M`. -/
lemma sig_far (hι : 0 ≤ ι) (hI : I univ = ENNReal.ofReal ι) {D : ℝ} (hD : 0 ≤ D)
    (hward : S.withDensity (fun ω => ENNReal.ofReal (ω ^ 2)) = ENNReal.ofReal (D ^ 2) • I)
    (Φ : H →L[ℂ] H) (hΦ : ‖Φ‖ ≤ 1) (hcomm : ∀ B, MeasurableSet B → Φ * P B = P B * Φ)
    (B : Set ℝ) (hB : MeasurableSet B) (M : ℝ) (hM : 0 < M) (hBM : ∀ ω ∈ B, M ≤ |ω|) :
    ‖sig x e P Φ B‖ ≤ D * (I B).toReal / M := by
  haveI := F.isFiniteMeasure_S
  have h1 := LaxChain.S_le_of_ward hI hward B hB M hM hBM
  rw [F.S_toReal B hB, F.I_toReal B hB] at h1
  have he : ‖P B e‖ ≤ D * ‖P B x‖ / M := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    rw [div_pow, mul_pow]; exact h1
  rw [F.I_toReal B hB]
  calc ‖sig x e P Φ B‖ ≤ ‖P B x‖ * ‖P B e‖ := F.norm_sig_le Φ hΦ hcomm B hB
    _ ≤ ‖P B x‖ * (D * ‖P B x‖ / M) := by gcongr
    _ = D * ‖P B x‖ ^ 2 / M := by ring

/-- `|σ(|ω| > h)| ≤ D ∫_{|ω|>h} dI/|ω|`. -/
theorem sig_far_le (hι : 0 ≤ ι) (hI : I univ = ENNReal.ofReal ι) {D : ℝ} (hD : 0 ≤ D)
    (hward : S.withDensity (fun ω => ENNReal.ofReal (ω ^ 2)) = ENNReal.ofReal (D ^ 2) • I)
    (Φ : H →L[ℂ] H) (hΦ : ‖Φ‖ ≤ 1) (hcomm : ∀ B, MeasurableSet B → Φ * P B = P B * Φ)
    {h : ℝ} (hh : 0 < h) :
    ‖sig x e P Φ {ω : ℝ | h < |ω|}‖ ≤ D * ∫ ω in {ω : ℝ | h < |ω|}, |ω|⁻¹ ∂I := by
  haveI : IsFiniteMeasure I := ⟨by rw [hI]; exact ENNReal.ofReal_lt_top⟩
  have hm : Measurable fun ω : ℝ => |ω| := continuous_abs.measurable
  have hBc : MeasurableSet {ω : ℝ | h < |ω|} := measurableSet_lt measurable_const hm
  have hint : IntegrableOn (fun ω : ℝ => |ω|⁻¹) {ω : ℝ | h < |ω|} I :=
    (integrable_const h⁻¹).integrableOn.mono' (hm.inv.aestronglyMeasurable.restrict)
      ((ae_restrict_iff' hBc).mpr (ae_of_all _ fun ω hω => by
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (abs_nonneg _))]
        exact inv_anti₀ hh (le_of_lt hω)))
  obtain ⟨R, hR⟩ : ∃ R, R = ∫ ω in {ω : ℝ | h < |ω|}, |ω|⁻¹ ∂I := ⟨_, rfl⟩
  have hIle : ∀ B : Set ℝ, (I B).toReal ≤ ι := fun B => by
    have h1 : I B ≤ ENNReal.ofReal ι := hI ▸ measure_mono (subset_univ B)
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rwa [ENNReal.toReal_ofReal hι] at h2
  have key : ∀ δ : ℝ, 0 < δ → ∀ n : ℕ,
      ‖sig x e P Φ {ω : ℝ | h < |ω|}‖ ≤ D * (R + δ / h ^ 2 * ι) + D * ι / (h + n * δ) := by
    intro δ hδ n
    let A : ℕ → Set ℝ := fun n => {ω | h < |ω| ∧ |ω| ≤ h + n * δ}
    let Bs : ℕ → Set ℝ := fun n => {ω | h + n * δ < |ω| ∧ |ω| ≤ h + (n + 1) * δ}
    let T : ℕ → Set ℝ := fun n => {ω | h + n * δ < |ω|}
    have hnδ : ∀ n : ℕ, 0 ≤ (n : ℝ) * δ := fun n => by positivity
    have hA : ∀ n, MeasurableSet (A n) := fun n =>
      (measurableSet_lt measurable_const hm).inter (measurableSet_le hm measurable_const)
    have hBs : ∀ n, MeasurableSet (Bs n) := fun n =>
      (measurableSet_lt measurable_const hm).inter (measurableSet_le hm measurable_const)
    have hT : ∀ n, MeasurableSet (T n) := fun n => measurableSet_lt measurable_const hm
    have hAsub : ∀ n, A n ⊆ {ω : ℝ | h < |ω|} := fun n ω hω => hω.1
    have hBsub : ∀ n, Bs n ⊆ {ω : ℝ | h < |ω|} := fun n ω hω => by
      simp only [Bs, mem_setOf_eq] at hω ⊢
      linarith [hω.1, hnδ n]
    have hA0 : A 0 = ∅ := by
      ext ω
      simp only [A, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and, not_le,
        Nat.cast_zero, zero_mul, add_zero]
      exact fun h1 => h1
    have hAsucc : ∀ n, A (n + 1) = A n ∪ Bs n := by
      intro n; ext ω
      simp only [A, Bs, mem_setOf_eq, mem_union]
      push_cast
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h3 : |ω| ≤ h + n * δ
        · exact Or.inl ⟨h1, h3⟩
        · exact Or.inr ⟨not_le.mp h3, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, by nlinarith⟩
        · exact ⟨by linarith [hnδ n], h2⟩
    have hABs : ∀ n, Disjoint (A n) (Bs n) := by
      intro n
      rw [Set.disjoint_left]
      intro ω h1 h2
      simp only [A, Bs, mem_setOf_eq] at h1 h2
      linarith [h1.2, h2.1]
    have hAT : ∀ n, A n ∪ T n = {ω : ℝ | h < |ω|} := by
      intro n; ext ω
      simp only [A, T, mem_setOf_eq, mem_union]
      constructor
      · rintro (⟨h1, _⟩ | h1)
        · exact h1
        · linarith [hnδ n]
      · intro h1
        by_cases h3 : |ω| ≤ h + n * δ
        · exact Or.inl ⟨h1, h3⟩
        · exact Or.inr (not_le.mp h3)
    have hATd : ∀ n, Disjoint (A n) (T n) := by
      intro n
      rw [Set.disjoint_left]
      intro ω h1 h2
      simp only [A, T, mem_setOf_eq] at h1 h2
      linarith [h1.2]
    have hclaim : ∀ n, ‖sig x e P Φ (A n)‖
        ≤ D * (∫ ω in A n, |ω|⁻¹ ∂I + δ / h ^ 2 * (I (A n)).toReal) := by
      intro n
      induction n with
      | zero =>
        rw [hA0]
        simp [sig, F.P_empty]
      | succ n ih =>
        rw [hAsucc n, F.sig_union Φ (hA n) (hBs n) (hABs n),
          setIntegral_union (hABs n) (hBs n) (hint.mono_set (hAsub n)) (hint.mono_set (hBsub n)),
          measure_union (hABs n) (hBs n), ENNReal.toReal_add (measure_ne_top _ _)
            (measure_ne_top _ _)]
        have ha : 0 < h + n * δ := by linarith [hnδ n]
        have h1 := F.sig_far hι hI hD hward Φ hΦ hcomm (Bs n) (hBs n) (h + n * δ) ha
          (fun ω hω => hω.1.le)
        have h2 : (I (Bs n)).toReal / (h + n * δ)
            ≤ ∫ ω in Bs n, |ω|⁻¹ ∂I + δ / h ^ 2 * (I (Bs n)).toReal := by
          have h3 : ∫ _ in Bs n, ((h + n * δ)⁻¹ - δ / h ^ 2) ∂I ≤ ∫ ω in Bs n, |ω|⁻¹ ∂I :=
            setIntegral_mono_on (integrable_const _).integrableOn (hint.mono_set (hBsub n))
              (hBs n) (fun ω hω => by
                simp only [Bs, mem_setOf_eq] at hω
                exact inv_sub_le hh (by linarith [hnδ n]) hδ hω.1 (by linarith [hω.2]))
          rw [setIntegral_const, smul_eq_mul, mul_sub] at h3
          have e : (I.real (Bs n)) = (I (Bs n)).toReal := rfl
          rw [e] at h3
          rw [div_eq_mul_inv]
          linarith
        have h3 : ‖sig x e P Φ (Bs n)‖
            ≤ D * (∫ ω in Bs n, |ω|⁻¹ ∂I + δ / h ^ 2 * (I (Bs n)).toReal) :=
          h1.trans (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h2 hD)
        calc ‖sig x e P Φ (A n) + sig x e P Φ (Bs n)‖ ≤ ‖sig x e P Φ (A n)‖ + ‖sig x e P Φ (Bs n)‖ :=
              norm_add_le _ _
          _ ≤ D * (∫ ω in A n, |ω|⁻¹ ∂I + δ / h ^ 2 * (I (A n)).toReal)
              + D * (∫ ω in Bs n, |ω|⁻¹ ∂I + δ / h ^ 2 * (I (Bs n)).toReal) := add_le_add ih h3
          _ = _ := by ring
    have ha : 0 < h + n * δ := by linarith [hnδ n]
    have hsplit : sig x e P Φ {ω : ℝ | h < |ω|} = sig x e P Φ (A n) + sig x e P Φ (T n) := by
      rw [← hAT n, F.sig_union Φ (hA n) (hT n) (hATd n)]
    have htail : ‖sig x e P Φ (T n)‖ ≤ D * ι / (h + n * δ) :=
      (F.sig_far hι hI hD hward Φ hΦ hcomm (T n) (hT n) (h + n * δ) ha (fun ω hω => le_of_lt hω)).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hIle _) hD) ha.le)
    have hAn : ∫ ω in A n, |ω|⁻¹ ∂I ≤ R := by
      rw [hR]
      exact setIntegral_mono_set hint
        (ae_of_all _ fun ω => inv_nonneg.mpr (abs_nonneg ω)) (hAsub n).eventuallySubset
    have hmain : ‖sig x e P Φ (A n)‖ ≤ D * (R + δ / h ^ 2 * ι) :=
      (hclaim n).trans (mul_le_mul_of_nonneg_left (add_le_add hAn
        (mul_le_mul_of_nonneg_left (hIle _) (by positivity))) hD)
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add hmain htail)
  rw [← hR]
  refine le_of_forall_pos_lt_add (fun ε hε => ?_)
  have hD1 : 0 < D + 1 := by linarith
  have hι1 : 0 < ι + 1 := by linarith
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = ε * h ^ 2 / (2 * ((D + 1) * (ι + 1))) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; positivity
  have e1 : D * (δ / h ^ 2 * ι) < ε / 2 := by
    have e : D * (δ / h ^ 2 * ι) = ε / 2 * (D * ι / ((D + 1) * (ι + 1))) := by
      rw [hδdef]; field_simp
    rw [e]
    refine mul_lt_of_lt_one_right (by positivity) ((div_lt_one (by positivity)).mpr ?_)
    nlinarith
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * (D * ι) / (ε * δ))
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have e2 : D * ι / (h + n * δ) < ε / 2 := by
    have hpos : 0 < h + n * δ := by nlinarith [mul_pos hn0 hδ]
    rw [div_lt_div_iff₀ hpos (by norm_num)]
    have h4 := (div_lt_iff₀ (mul_pos hε hδ)).1 hn
    nlinarith [mul_pos hε hh]
  have := key δ hδ n
  rw [mul_add] at this
  linarith

/-- **kz:lem:split** at a fibre: for a contraction `Φ` commuting with the spectral
projections, with the Ward identity `ω² dS = D² dI` and `⟨1_{[-h,h]}(K) x, e⟩ = 0`,
`|⟨x, Φe⟩| ≤ I([-h,h])^{1/2} ‖(1-Φ)e‖ + D ∫_{|ω|>h} dI/|ω|`. -/
theorem split (hι : 0 ≤ ι) (hI : I univ = ENNReal.ofReal ι) {D : ℝ} (hD : 0 ≤ D)
    (hward : S.withDensity (fun ω => ENNReal.ofReal (ω ^ 2)) = ENNReal.ofReal (D ^ 2) • I)
    (Φ : H →L[ℂ] H) (hΦ : ‖Φ‖ ≤ 1) (hcomm : ∀ B, MeasurableSet B → Φ * P B = P B * Φ)
    {h : ℝ} (hh : 0 < h) (h0 : ⟪P (Icc (-h) h) x, e⟫_ℂ = 0) :
    ‖⟪x, Φ e⟫_ℂ‖ ≤ Real.sqrt ((I (Icc (-h) h)).toReal) * ‖e - Φ e‖
      + D * ∫ ω in {ω : ℝ | h < |ω|}, |ω|⁻¹ ∂I := by
  have hE : MeasurableSet (Icc (-h) h) := measurableSet_Icc
  have hBc : MeasurableSet {ω : ℝ | h < |ω|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hU : Icc (-h) h ∪ {ω : ℝ | h < |ω|} = univ := by
    ext ω
    simp only [mem_union, mem_Icc, mem_setOf_eq, mem_univ, iff_true]
    rcases le_or_gt |ω| h with h1 | h1
    · exact Or.inl (abs_le.1 h1)
    · exact Or.inr h1
  have hd : Disjoint (Icc (-h) h) {ω : ℝ | h < |ω|} := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact absurd (abs_le.2 h1) (not_le.2 h2)
  have hsplit : ⟪x, Φ e⟫_ℂ = sig x e P Φ (Icc (-h) h) + sig x e P Φ {ω : ℝ | h < |ω|} := by
    show ⟪x, Φ e⟫_ℂ = _
    rw [← F.sig_univ, ← hU, F.sig_union Φ hE hBc hd]
  have h1 : sig x e P Φ (Icc (-h) h) = ⟪P (Icc (-h) h) x, Φ e - e⟫_ℂ := by
    have e1 : Φ (P (Icc (-h) h) e) = P (Icc (-h) h) (Φ e) := by
      rw [← ContinuousLinearMap.mul_apply, hcomm _ hE, ContinuousLinearMap.mul_apply]
    have e2 : ⟪x, P (Icc (-h) h) (Φ e)⟫_ℂ = ⟪P (Icc (-h) h) x, Φ e⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, F.P_adj _ hE]
    show ⟪x, Φ (P (Icc (-h) h) e)⟫_ℂ = _
    rw [e1, e2, inner_sub_right, h0, sub_zero]
  have h2 : ‖sig x e P Φ (Icc (-h) h)‖ ≤ Real.sqrt ((I (Icc (-h) h)).toReal) * ‖e - Φ e‖ := by
    rw [h1, F.I_toReal _ hE, Real.sqrt_sq (norm_nonneg _), norm_sub_rev e]
    exact norm_inner_le_norm _ _
  have h3 := F.sig_far_le hι hI hD hward Φ hΦ hcomm hh
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add h2 h3)

end Fibre.GenFibreData

end Kpz

namespace Kpz.ZeroMomentum

/-! ### The kernel `κ_t` and eq:X2-current-measure -/

lemma continuous_kernT (t : ℝ) : Continuous (kernT t) := by
  rw [continuous_iff_continuousAt]
  intro ω
  rcases eq_or_ne ω 0 with rfl | hω
  · rw [← continuousWithinAt_compl_self]
    show Tendsto (kernT t) (𝓝[≠] 0) (𝓝 (kernT t 0))
    have h0 : kernT t 0 = 2 * (t ^ 2 / 2) := by unfold kernT; rw [if_pos rfl]; ring
    rw [h0]
    refine ((tendsto_one_sub_cos_div t).const_mul 2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k hk
    have hk' : k ≠ 0 := hk
    unfold kernT
    rw [if_neg hk']; ring
  · have h1 : kernT t =ᶠ[𝓝 ω] fun ω => 2 * (1 - Real.cos (ω * t)) / ω ^ 2 := by
      filter_upwards [isOpen_ne.mem_nhds hω] with y hy
      unfold kernT
      rw [if_neg hy]
    refine ContinuousAt.congr ?_ h1.symm
    exact (show ContinuousAt (fun x : ℝ => 2 * (1 - Real.cos (x * t))) ω by fun_prop).div
      (show ContinuousAt (fun x : ℝ => x ^ 2) ω by fun_prop) (pow_ne_zero 2 hω)

/-- `κ_t` as a bounded continuous function. -/
def kernB (t : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (kernT t) (continuous_kernT t) (t ^ 2)
    (fun ω => by rw [Real.norm_of_nonneg (kernT_nonneg t ω)]; exact kernT_le t ω)

lemma kernB_apply (t ω : ℝ) : kernB t ω = kernT t ω := rfl

lemma one_sub_cos_eq (t ω : ℝ) : 1 - Real.cos (ω * t) = ω ^ 2 / 2 * kernT t ω := by
  unfold kernT
  split_ifs with h
  · rw [h]; simp
  · field_simp

end Kpz.ZeroMomentum

namespace Kpz.Fibre.GenChainData

open Kpz.ZeroMomentum

variable {ι : ℝ} {I S : ℝ → Measure ℝ} {ct : ℝ → ℤ → ℝ} (X : GenChainData ι I S ct)

include X

/-- lem:current-moments(v) in the form quoted in the introduction of kz:sec:
`2(1 - C(k,t)) = D_k² ∫ κ_t dI_k`. -/
theorem one_sub_eq_kern (k t : ℝ) :
    1 - ∑' x : ℤ, Real.cos (k * x) * ct t x = Dk k ^ 2 / 2 * ∫ ω, kernT t ω ∂(I k) := by
  haveI := X.S_prob k
  rw [X.one_sub_cos_sum_eq]
  have h1 : ∫ ω, kernT t ω ∂((S k).withDensity fun ω => ENNReal.ofReal (ω ^ 2))
      = ∫ ω, ω ^ 2 * kernT t ω ∂(S k) := by
    rw [integral_withDensity_eq_integral_toReal_smul
      (show Measurable fun ω : ℝ => ENNReal.ofReal (ω ^ 2) from
        ENNReal.measurable_ofReal.comp (by fun_prop))
      (ae_of_all _ fun ω => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (sq_nonneg ω)]
  rw [X.ward k, integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul] at h1
  calc ∫ ω, (1 - Real.cos (ω * t)) ∂(S k)
      = ∫ ω, 2⁻¹ * (ω ^ 2 * kernT t ω) ∂(S k) :=
        integral_congr_ae (ae_of_all _ fun ω => by simp only; rw [one_sub_cos_eq]; ring)
    _ = 2⁻¹ * ∫ ω, ω ^ 2 * kernT t ω ∂(S k) := integral_const_mul _ _
    _ = _ := by rw [← h1]; ring

/-- **eq:X2-current-measure**: `X₂(t) = ∫ κ_t dI_0`, from `tendsto_second`,
`one_sub_eq_kern` and the convergence `∫ κ_t dI_k → ∫ κ_t dI_0` as `k → 0`. -/
theorem second_eq (t : ℝ)
    (hcont : Tendsto (fun k => ∫ ω, kernT t ω ∂(I k)) (𝓝[≠] 0) (𝓝 (∫ ω, kernT t ω ∂(I 0)))) :
    ∑' x : ℤ, (x : ℝ) ^ 2 * ct t x = ∫ ω, kernT t ω ∂(I 0) := by
  have h1 := X.tendsto_second t
  have hD : Tendsto (fun k : ℝ => Dk k ^ 2 / k ^ 2) (𝓝[≠] 0) (𝓝 1) := by
    have h := (tendsto_one_sub_cos_div 1).const_mul 2
    rw [show (2 : ℝ) * (1 ^ 2 / 2) = 1 by norm_num] at h
    refine h.congr fun k => ?_
    rw [Dk_sq, mul_one]; ring
  have h2 : Tendsto (fun k : ℝ => (1 - ∑' x : ℤ, Real.cos (k * x) * ct t x) / k ^ 2) (𝓝[≠] 0)
      (𝓝 (1 / 2 * (1 * ∫ ω, kernT t ω ∂(I 0)))) := by
    refine ((hD.mul hcont).const_mul (1 / 2 : ℝ)).congr fun k => ?_
    rw [X.one_sub_eq_kern]; ring
  have h3 := tendsto_nhds_unique h1 h2
  linarith

end Kpz.Fibre.GenChainData

namespace Kpz.LaxChain

open Kpz.ZeroMomentum

variable {c : LConsts} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem LChain.one_sub_Ckt_eq_kern (X : LChain c H) (k t : ℝ) :
    1 - Ckt X k t = Dk k ^ 2 / 2 * ∫ ω, kernT t ω ∂(X.I k) := X.data.one_sub_eq_kern k t

end Kpz.LaxChain

namespace Kpz

open Kpz.ZeroMomentum

section Chain

variable {c : Consts} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- lem:current-moments(v) for a chain of Part I: `2(1 - C(k,t)) = D_k² ∫ κ_t dI_k`. -/
theorem Chain.one_sub_Ckt_eq_kern (X : Chain c H) (k t : ℝ) :
    1 - Ckt X k t = Dk k ^ 2 / 2 * ∫ ω, kernT t ω ∂(X.I k) :=
  X.toL.one_sub_Ckt_eq_kern k t

/-- **eq:X2-current-measure**: `X₂(t) = ∫ κ_t dI_0`, from `tendsto_X2`,
`one_sub_Ckt_eq_kern` and the convergence `∫ κ_t dI_k → ∫ κ_t dI_0` as `k → 0`. -/
theorem Chain.X2_eq_of_tendsto (X : Chain c H) (t : ℝ)
    (hcont : Tendsto (fun k => ∫ ω, kernT t ω ∂(X.I k)) (𝓝[≠] 0)
      (𝓝 (∫ ω, kernT t ω ∂(X.I 0)))) :
    X2 X t = ∫ ω, kernT t ω ∂(X.I 0) := X.toL.data.second_eq t hcont

end Chain

end Kpz

namespace Kpz.Inputs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {V : ℝ → H →L[ℂ] H} {P : Set ℝ → H →L[ℂ] H}

/-- If the weak derivative of `V_t e` at `t = 0` is `c x` with `c ≠ 0` and the spectral measure
of `e` is symmetric, then `⟨1_B(K) x, e⟩ = 0` for every symmetric Borel set `B`
(in the manuscript: `⟨K 1_B(K) e, e⟩ = ∫_B ω dS = 0`, proof of kz:lem:split). -/
theorem SpecRes.inner_proj_eq_zero (hS : SpecRes V P) (hV : UGroup V) {e x : H} {c : ℂ}
    (hc : c ≠ 0)
    (hder : ∀ a : H, Tendsto (fun t : ℝ => ⟪a, V t e - e⟫_ℂ / t) (𝓝[≠] 0) (𝓝 (c * ⟪a, x⟫_ℂ)))
    (hsym : (hS.sm e).map (fun ω : ℝ => -ω) = hS.sm e)
    {B : Set ℝ} (hB : MeasurableSet B) (hBs : ∀ ω, ω ∈ B → -ω ∈ B) : ⟪P B x, e⟫_ℂ = 0 := by
  obtain ⟨ν, hν⟩ : ∃ ν : Measure ℝ, ν = (hS.sm e).restrict B := ⟨_, rfl⟩
  haveI : IsFiniteMeasure ν := by rw [hν]; infer_instance
  have hpre : (fun ω : ℝ => -ω) ⁻¹' B = B := by
    ext ω
    simp only [mem_preimage]
    exact ⟨fun h => by simpa using hBs _ h, fun h => hBs _ h⟩
  have hνs : ν.map (fun ω : ℝ => -ω) = ν := by
    rw [hν]
    have h := Measure.restrict_map (μ := hS.sm e) measurable_neg hB
    rw [hpre, hsym] at h
    exact h.symm
  have heven : ∀ t : ℝ, charFun ν (-t) = charFun ν t := by
    intro t
    have h1 := charFun_map_mul (μ := ν) (-1) t
    have h2 : (fun ω : ℝ => -1 * ω) = fun ω => -ω := by funext ω; ring
    rw [h2, hνs] at h1
    rw [h1]; congr 1; ring
  have hin : ∀ t : ℝ, ⟪P B e, V t e⟫_ℂ = charFun ν t := by
    intro t
    have hcm : V t * P B = P B * V t :=
      hS.comm hV (fun s => by rw [← hV.add, ← hV.add, add_comm]) hB
    have e1 : V t (P B e) = P B (V t e) := by
      rw [← ContinuousLinearMap.mul_apply, hcm]; rfl
    have e2 : ⟪P B e, P B (V t e)⟫_ℂ = ⟪P B e, V t e⟫_ℂ := by
      rw [← hS.inner_proj_left hB, ← ContinuousLinearMap.mul_apply, hS.idem hB]
    rw [hν, ← hS.sm_proj hB e, hS.charFun_sm, e1, e2]
  have hd := hder (P B e)
  have hf : ∀ t : ℝ, ⟪P B e, V t e - e⟫_ℂ = charFun ν t - charFun ν 0 := by
    intro t
    rw [inner_sub_right, hin t, ← hin 0, hV.zero, ContinuousLinearMap.one_apply]
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := (continuous_neg (G := ℝ)).tendsto 0
      rw [neg_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact neg_ne_zero.2 ht
  have hd3 : Tendsto (fun t : ℝ => ⟪P B e, V t e - e⟫_ℂ / t) (𝓝[≠] 0)
      (𝓝 (-(c * ⟪P B e, x⟫_ℂ))) := by
    refine ((hd.comp hneg).neg).congr fun t => ?_
    show -(⟪P B e, V (-t) e - e⟫_ℂ / ((-t : ℝ) : ℂ)) = ⟪P B e, V t e - e⟫_ℂ / t
    rw [hf, hf, heven]
    push_cast
    rw [div_neg, neg_neg]
  have hL := tendsto_nhds_unique hd hd3
  have hz : ⟪P B e, x⟫_ℂ = 0 := by
    have h : c * ⟪P B e, x⟫_ℂ = 0 := by linear_combination (1 / 2 : ℂ) * hL
    exact (mul_eq_zero.1 h).resolve_left hc
  rw [hS.inner_proj_left hB, ← inner_conj_symm, hz, map_zero]

end Kpz.Inputs

namespace Kpz.ZeroMomentum

/-! ### The portmanteau inequalities -/

/-- `y` clamped to `[0,1]`. -/
def clamp (y : ℝ) : ℝ := max 0 (min 1 y)

lemma clamp_nonneg (y : ℝ) : 0 ≤ clamp y := le_max_left _ _

lemma clamp_le_one (y : ℝ) : clamp y ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma clamp_of_one_le {y : ℝ} (h : 1 ≤ y) : clamp y = 1 := by
  unfold clamp; rw [min_eq_left h, max_eq_right zero_le_one]

lemma clamp_of_nonpos {y : ℝ} (h : y ≤ 0) : clamp y = 0 := by
  unfold clamp; rw [min_eq_right (h.trans zero_le_one), max_eq_left h]

lemma continuous_clamp : Continuous clamp := by unfold clamp; fun_prop

/-- The portmanteau inequality (introduction of kz:sec) for a bounded nonnegative function `F` that is the
pointwise limit of bounded continuous functions `f n ≥ F`: if `∫ f dμ_i → ∫ f dμ` for every
bounded continuous `f`, then eventually `∫ F dμ_i ≤ ∫ F dμ + ε`. -/
lemma eventually_integral_le_add {ι : Type*} {l : Filter ι} {μs : ι → Measure ℝ}
    {μ : Measure ℝ} [∀ i, IsFiniteMeasure (μs i)] [IsFiniteMeasure μ]
    (hw : ∀ f : ℝ →ᵇ ℝ, Tendsto (fun i => ∫ ω, f ω ∂(μs i)) l (𝓝 (∫ ω, f ω ∂μ)))
    {F : ℝ → ℝ} (hFm : Measurable F) (hF0 : ∀ ω, 0 ≤ F ω)
    (f : ℕ → ℝ →ᵇ ℝ) {C : ℝ} (hfC : ∀ n ω, f n ω ≤ C) (hFf : ∀ n ω, F ω ≤ f n ω)
    (hlim : ∀ ω, Tendsto (fun n => f n ω) atTop (𝓝 (F ω))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∫ ω, F ω ∂(μs i) ≤ ∫ ω, F ω ∂μ + ε := by
  have hdc : Tendsto (fun n => ∫ ω, f n ω ∂μ) atTop (𝓝 (∫ ω, F ω ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (f n).continuous.aestronglyMeasurable) (integrable_const C)
      (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ hlim)
    rw [Real.norm_of_nonneg ((hF0 ω).trans (hFf n ω))]
    exact hfC n ω
  obtain ⟨n, hn⟩ := (hdc.eventually (gt_mem_nhds
    (show ∫ ω, F ω ∂μ < ∫ ω, F ω ∂μ + ε / 2 by linarith))).exists
  have h2 := (hw (f n)).eventually (gt_mem_nhds
    (show ∫ ω, f n ω ∂μ < ∫ ω, f n ω ∂μ + ε / 2 by linarith))
  filter_upwards [h2] with i hi
  have hFi : Integrable F (μs i) :=
    (integrable_const C).mono' hFm.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (hF0 ω)]; exact (hFf 0 ω).trans (hfC 0 ω))
  have h3 : ∫ ω, F ω ∂(μs i) ≤ ∫ ω, f n ω ∂(μs i) :=
    integral_mono hFi ((f n).integrable _) (fun ω => hFf n ω)
  linarith

/-- Continuous cutoffs decreasing to `1_{[-h,h]}`. -/
def cutIn (h : ℝ) (n : ℕ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun ω => clamp (1 - (n : ℝ) * (|ω| - h)))
    (continuous_clamp.comp (by fun_prop)) 1
    (fun ω => by rw [Real.norm_of_nonneg (clamp_nonneg _)]; exact clamp_le_one _)

/-- Continuous functions decreasing to `|ω|⁻¹ 1_{|ω| ≥ h}`. -/
def cutOut (h : ℝ) (hh : 0 < h) (n : ℕ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ω => (max h |ω|)⁻¹ * clamp (1 - (n : ℝ) * (h - |ω|)))
    ((Continuous.inv₀ (by fun_prop) (fun ω => (lt_of_lt_of_le hh (le_max_left _ _)).ne')).mul
      (continuous_clamp.comp (by fun_prop))) h⁻¹
    (fun ω => by
      have h1 : 0 < max h |ω| := lt_of_lt_of_le hh (le_max_left _ _)
      rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 h1.le) (clamp_nonneg _))]
      calc (max h |ω|)⁻¹ * clamp (1 - (n : ℝ) * (h - |ω|)) ≤ h⁻¹ * 1 :=
            mul_le_mul (inv_anti₀ hh (le_max_left _ _)) (clamp_le_one _) (clamp_nonneg _)
              (inv_nonneg.2 hh.le)
        _ = h⁻¹ := mul_one _)

/-- Portmanteau for the closed set `[-h,h]`. -/
lemma eventually_real_Icc_le {ι : Type*} {l : Filter ι} {μs : ι → Measure ℝ}
    {μ : Measure ℝ} [∀ i, IsFiniteMeasure (μs i)] [IsFiniteMeasure μ]
    (hw : ∀ f : ℝ →ᵇ ℝ, Tendsto (fun i => ∫ ω, f ω ∂(μs i)) l (𝓝 (∫ ω, f ω ∂μ)))
    (h : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, (μs i (Icc (-h) h)).toReal ≤ (μ (Icc (-h) h)).toReal + ε := by
  have hE : MeasurableSet (Icc (-h) h) := measurableSet_Icc
  have key := eventually_integral_le_add hw (F := (Icc (-h) h).indicator 1)
    (measurable_one.indicator hE)
    (fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω) (cutIn h) (C := 1)
    (fun n ω => clamp_le_one _)
    (fun n ω => by
      show (Icc (-h) h).indicator 1 ω ≤ clamp (1 - (n : ℝ) * (|ω| - h))
      by_cases hω : ω ∈ Icc (-h) h
      · rw [Set.indicator_of_mem hω, Pi.one_apply]
        have h1 : |ω| ≤ h := abs_le.2 hω
        have h2 : (n : ℝ) * (|ω| - h) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (by linarith)
        rw [clamp_of_one_le (by linarith)]
      · rw [Set.indicator_of_notMem hω]
        exact clamp_nonneg _)
    (fun ω => by
      show Tendsto (fun n : ℕ => clamp (1 - (n : ℝ) * (|ω| - h))) atTop
        (𝓝 ((Icc (-h) h).indicator 1 ω))
      by_cases hω : ω ∈ Icc (-h) h
      · rw [Set.indicator_of_mem hω, Pi.one_apply]
        have h1 : |ω| ≤ h := abs_le.2 hω
        refine tendsto_const_nhds.congr fun n => ?_
        have h2 : (n : ℝ) * (|ω| - h) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (by linarith)
        rw [clamp_of_one_le (by linarith)]
      · rw [Set.indicator_of_notMem hω]
        have h1 : h < |ω| := by
          by_contra hcon
          exact hω (abs_le.1 (not_lt.1 hcon))
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / (|ω| - h))
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        have h2 : (1 : ℝ) / (|ω| - h) < n := lt_of_lt_of_le hN (by exact_mod_cast hn)
        have h3 := (div_lt_iff₀ (by linarith)).1 h2
        rw [clamp_of_nonpos (by linarith)]) hε
  filter_upwards [key] with i hi
  rw [integral_indicator_one hE, integral_indicator_one hE] at hi
  exact hi

/-- Portmanteau for the upper semicontinuous function `|ω|⁻¹ 1_{|ω| ≥ h}`. -/
lemma eventually_setIntegral_inv_le {ι : Type*} {l : Filter ι} {μs : ι → Measure ℝ}
    {μ : Measure ℝ} [∀ i, IsFiniteMeasure (μs i)] [IsFiniteMeasure μ]
    (hw : ∀ f : ℝ →ᵇ ℝ, Tendsto (fun i => ∫ ω, f ω ∂(μs i)) l (𝓝 (∫ ω, f ω ∂μ)))
    {h : ℝ} (hh : 0 < h) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∫ ω in {ω : ℝ | h ≤ |ω|}, |ω|⁻¹ ∂(μs i)
      ≤ ∫ ω in {ω : ℝ | h ≤ |ω|}, |ω|⁻¹ ∂μ + ε := by
  have hm : MeasurableSet {ω : ℝ | h ≤ |ω|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have key := eventually_integral_le_add hw
    (F := {ω : ℝ | h ≤ |ω|}.indicator fun ω => |ω|⁻¹)
    (continuous_abs.measurable.inv.indicator hm)
    (fun ω => Set.indicator_nonneg (fun ω _ => inv_nonneg.2 (abs_nonneg ω)) ω) (cutOut h hh)
    (C := h⁻¹)
    (fun n ω => by
      have h1 : 0 < max h |ω| := lt_of_lt_of_le hh (le_max_left _ _)
      show (max h |ω|)⁻¹ * clamp (1 - (n : ℝ) * (h - |ω|)) ≤ h⁻¹
      calc (max h |ω|)⁻¹ * clamp (1 - (n : ℝ) * (h - |ω|)) ≤ h⁻¹ * 1 :=
            mul_le_mul (inv_anti₀ hh (le_max_left _ _)) (clamp_le_one _) (clamp_nonneg _)
              (inv_nonneg.2 hh.le)
        _ = h⁻¹ := mul_one _)
    (fun n ω => by
      have h1 : 0 < max h |ω| := lt_of_lt_of_le hh (le_max_left _ _)
      show {ω : ℝ | h ≤ |ω|}.indicator (fun ω => |ω|⁻¹) ω
        ≤ (max h |ω|)⁻¹ * clamp (1 - (n : ℝ) * (h - |ω|))
      by_cases hω : ω ∈ {ω : ℝ | h ≤ |ω|}
      · rw [Set.indicator_of_mem hω]
        have h2 : h ≤ |ω| := hω
        have h3 : (n : ℝ) * (h - |ω|) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (by linarith)
        rw [clamp_of_one_le (by linarith), max_eq_right h2, mul_one]
      · rw [Set.indicator_of_notMem hω]
        exact mul_nonneg (inv_nonneg.2 h1.le) (clamp_nonneg _))
    (fun ω => by
      show Tendsto (fun n : ℕ => (max h |ω|)⁻¹ * clamp (1 - (n : ℝ) * (h - |ω|))) atTop
        (𝓝 ({ω : ℝ | h ≤ |ω|}.indicator (fun ω => |ω|⁻¹) ω))
      by_cases hω : ω ∈ {ω : ℝ | h ≤ |ω|}
      · rw [Set.indicator_of_mem hω]
        have h2 : h ≤ |ω| := hω
        refine tendsto_const_nhds.congr fun n => ?_
        have h3 : (n : ℝ) * (h - |ω|) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (by linarith)
        rw [clamp_of_one_le (by linarith), max_eq_right h2, mul_one]
      · rw [Set.indicator_of_notMem hω]
        have h1 : |ω| < h := not_le.1 hω
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / (h - |ω|))
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        have h2 : (1 : ℝ) / (h - |ω|) < n := lt_of_lt_of_le hN (by exact_mod_cast hn)
        have h3 := (div_lt_iff₀ (by linarith)).1 h2
        rw [clamp_of_nonpos (by linarith), mul_zero]) hε
  filter_upwards [key] with i hi
  rw [integral_indicator hm, integral_indicator hm] at hi
  exact hi

end Kpz.ZeroMomentum
