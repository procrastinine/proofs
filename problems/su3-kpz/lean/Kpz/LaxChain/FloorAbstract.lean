import Kpz.LaxChain.FibreBasic

/-!
# The abstract inequality behind thm:floor

For the spectral data `GenFibreData` of a charge and its current, let `Φ` be a contraction commuting with the spectral projections of `K(k)`.
If the Ward identity `ω² dS_k = D² dI_k` holds, then

  `D · |⟨x_k, Φ e_k⟩| ≤ m_1(k) = ∫ |ω| dS_k`.

The manuscript defines the complex measure `σ_k(B) = ⟨e_k, 1_B(K(k)) Φ e_k⟩`, shows
`|σ_k| ≤ S_k`, hence `|∫ ω dσ_k| ≤ m_1(k)`, and uses the fibre identity `K(k)e_k = c_k x_k`
(lem:ward) to get `∫ ω dσ_k = c̄_k ⟨x_k, Φ e_k⟩`, `|c_k| = D_k`. Here we use the finitely
additive set function `σ(B) = ⟨x_k, Φ 1_B(K(k)) e_k⟩` instead: `|σ(B)| ≤ ‖1_B x_k‖ ‖1_B e_k‖`,
and on a set `B` where `|ω| ≤ M` the Ward identity gives `D² I_k(B) ≤ M² S_k(B)`, hence
`D |σ(B)| ≤ M S_k(B)`. Summing over the shells `jh ≤ |ω| < (j+1)h`, `j ≤ n`, and bounding the
tail `|ω| ≥ (n+1)h` by Chebyshev's inequality gives
`D |⟨x_k, Φ e_k⟩| ≤ m_1(k) + h S_k(ℝ) + ιD²/((n+1)h)` for all `h > 0` and `n`. So only the
measure-level Ward identity eq:ward is used, not the vector identity `K(k)e_k = c_k x_k`.
-/

set_option linter.unusedSectionVars false

noncomputable section

open Real MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal

namespace Kpz

/-- The Ward identity evaluated on a Borel set. -/
lemma ward_apply {I S : Measure ℝ} {D : ℝ}
    (hward : S.withDensity (fun ω => ENNReal.ofReal (ω ^ 2)) = ENNReal.ofReal (D ^ 2) • I)
    (B : Set ℝ) (hB : MeasurableSet B) :
    ∫⁻ ω in B, ENNReal.ofReal (ω ^ 2) ∂S = ENNReal.ofReal (D ^ 2) * I B := by
  have := congrArg (fun μ : Measure ℝ => μ B) hward
  simpa only [withDensity_apply _ hB, Measure.smul_apply, smul_eq_mul] using this

namespace Fibre.GenFibreData

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {I S : Measure ℝ}

/-- The finitely additive set function `σ(B) = ⟨x_k, Φ 1_B(K(k)) e_k⟩`. -/
def sig (x e : H) (P : Set ℝ → (H →L[ℂ] H)) (Φ : H →L[ℂ] H) (B : Set ℝ) : ℂ :=
  ⟪x, Φ (P B e)⟫_ℂ

variable {x e : H} {P : Set ℝ → (H →L[ℂ] H)} (F : GenFibreData H I S x e P)

include F

lemma sig_union (Φ : H →L[ℂ] H) {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : Disjoint A B) : sig x e P Φ (A ∪ B) = sig x e P Φ A + sig x e P Φ B := by
  simp only [sig, F.P_union A B hA hB hAB, ContinuousLinearMap.add_apply, map_add, inner_add_right]

lemma sig_univ (Φ : H →L[ℂ] H) : sig x e P Φ univ = ⟪x, Φ e⟫_ℂ := by
  simp [sig, F.P_univ]

lemma norm_sig_le (Φ : H →L[ℂ] H) (hΦ : ‖Φ‖ ≤ 1)
    (hcomm : ∀ B, MeasurableSet B → Φ * P B = P B * Φ) (B : Set ℝ) (hB : MeasurableSet B) :
    ‖sig x e P Φ B‖ ≤ ‖P B x‖ * ‖P B e‖ := by
  have h1 : P B e = P B (P B e) := by
    rw [← ContinuousLinearMap.mul_apply, F.P_idem B hB]
  have h2 : Φ (P B (P B e)) = P B (Φ (P B e)) := by
    rw [← ContinuousLinearMap.mul_apply, hcomm B hB, ContinuousLinearMap.mul_apply]
  have h3 : ∀ y : H, ⟪x, P B y⟫_ℂ = ⟪P B x, y⟫_ℂ := by
    intro y
    rw [← ContinuousLinearMap.adjoint_inner_left, F.P_adj B hB]
  have h4 : sig x e P Φ B = ⟪P B x, Φ (P B e)⟫_ℂ := by
    unfold sig
    conv_lhs => rw [h1, h2]
    exact h3 _
  rw [h4]
  calc ‖⟪P B x, Φ (P B e)⟫_ℂ‖ ≤ ‖P B x‖ * ‖Φ (P B e)‖ := norm_inner_le_norm _ _
    _ ≤ ‖P B x‖ * ‖P B e‖ := by
        gcongr; exact norm_apply_le_of_norm_le_one Φ hΦ _

/-- On a set where `|ω| ≤ M`: `D |σ(B)| ≤ M S_k(B)`. -/
lemma shell {D : ℝ} (hD : 0 ≤ D)
    (hward : S.withDensity (fun ω => ENNReal.ofReal (ω ^ 2)) = ENNReal.ofReal (D ^ 2) • I)
    (Φ : H →L[ℂ] H) (hΦ : ‖Φ‖ ≤ 1) (hcomm : ∀ B, MeasurableSet B → Φ * P B = P B * Φ)
    (B : Set ℝ) (hB : MeasurableSet B) (M : ℝ) (hM : 0 ≤ M) (hBM : ∀ ω ∈ B, |ω| ≤ M) :
    D * ‖sig x e P Φ B‖ ≤ M * (S B).toReal := by
  haveI := F.isFiniteMeasure_S
  have hW : ENNReal.ofReal (D ^ 2) * I B ≤ ENNReal.ofReal (M ^ 2) * S B := by
    rw [← ward_apply hward B hB, ← setLIntegral_const]
    apply setLIntegral_mono measurable_const
    intro ω hω
    apply ENNReal.ofReal_le_ofReal
    have h1 := hBM ω hω
    have h2 := abs_nonneg ω
    rw [← sq_abs ω]; nlinarith
  have hSfin : S B ≠ ⊤ := measure_ne_top S B
  have hWr : D ^ 2 * (I B).toReal ≤ M ^ 2 * (S B).toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSfin) hW
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
      ENNReal.toReal_ofReal (sq_nonneg _)] at this
  rw [F.I_toReal B hB, F.S_toReal B hB] at hWr
  rw [F.S_toReal B hB]
  have h1 : D * ‖P B x‖ ≤ M * ‖P B e‖ := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
    rw [mul_pow, mul_pow]; exact hWr
  calc D * ‖sig x e P Φ B‖ ≤ D * (‖P B x‖ * ‖P B e‖) :=
        mul_le_mul_of_nonneg_left (F.norm_sig_le Φ hΦ hcomm B hB) hD
    _ = (D * ‖P B x‖) * ‖P B e‖ := by ring
    _ ≤ (M * ‖P B e‖) * ‖P B e‖ := by gcongr
    _ = M * ‖P B e‖ ^ 2 := by ring

/-- Tail: on a set where `|ω| ≥ M > 0`, `D |σ(B)| ≤ 2D²/M` (Chebyshev). -/
lemma tail {ι : ℝ} (hι : 0 < ι) (hI : I univ = ENNReal.ofReal ι) {D : ℝ} (hD : 0 ≤ D)
    (hward : S.withDensity (fun ω => ENNReal.ofReal (ω ^ 2)) = ENNReal.ofReal (D ^ 2) • I)
    (Φ : H →L[ℂ] H) (hΦ : ‖Φ‖ ≤ 1) (hcomm : ∀ B, MeasurableSet B → Φ * P B = P B * Φ)
    (B : Set ℝ) (hB : MeasurableSet B) (M : ℝ) (hM : 0 < M) (hBM : ∀ ω ∈ B, M ≤ |ω|) :
    D * ‖sig x e P Φ B‖ ≤ ι * D ^ 2 / M := by
  haveI := F.isFiniteMeasure_S
  have hIB : I B ≤ ENNReal.ofReal ι := hI ▸ measure_mono (subset_univ B)
  have hW : ENNReal.ofReal (M ^ 2) * S B ≤ ENNReal.ofReal (D ^ 2) * ENNReal.ofReal ι := by
    calc ENNReal.ofReal (M ^ 2) * S B = ∫⁻ _ in B, ENNReal.ofReal (M ^ 2) ∂S :=
          (setLIntegral_const B _).symm
      _ ≤ ∫⁻ ω in B, ENNReal.ofReal (ω ^ 2) ∂S := by
          apply setLIntegral_mono (by fun_prop)
          intro ω hω
          apply ENNReal.ofReal_le_ofReal
          have h1 := hBM ω hω
          rw [← sq_abs ω]; nlinarith
      _ = ENNReal.ofReal (D ^ 2) * I B := ward_apply hward B hB
      _ ≤ ENNReal.ofReal (D ^ 2) * ENNReal.ofReal ι := by gcongr
  have hWr : M ^ 2 * (S B).toReal ≤ D ^ 2 * ι := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      hW
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
      ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal hι.le] at this
  rw [F.S_toReal B hB] at hWr
  have hx : ‖P B x‖ ≤ Real.sqrt ι := by
    calc ‖P B x‖ ≤ ‖x‖ := F.norm_P_apply_le B hB _
      _ = Real.sqrt ι := F.norm_x hι.le hI
  have he : ‖P B e‖ ≤ Real.sqrt ι * D / M := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    rw [div_pow, mul_pow, Real.sq_sqrt hι.le, le_div_iff₀ (by positivity)]
    linarith
  calc D * ‖sig x e P Φ B‖ ≤ D * (‖P B x‖ * ‖P B e‖) :=
        mul_le_mul_of_nonneg_left (F.norm_sig_le Φ hΦ hcomm B hB) hD
    _ ≤ D * (Real.sqrt ι * (Real.sqrt ι * D / M)) := by gcongr
    _ = D * (Real.sqrt ι * Real.sqrt ι) * D / M := by ring
    _ = ι * D ^ 2 / M := by rw [Real.mul_self_sqrt hι.le]; ring

/-- Integrability of `|ω|` for `S_k` (from `∫ ω² dS_k = ιD²`). -/
lemma integrable_abs {ι : ℝ} (hI : I univ = ENNReal.ofReal ι) {D : ℝ}
    (hward : S.withDensity (fun ω => ENNReal.ofReal (ω ^ 2)) = ENNReal.ofReal (D ^ 2) • I) :
    Integrable (fun ω : ℝ => |ω|) S := by
  haveI := F.isFiniteMeasure_S
  have hlin : ∫⁻ ω, ENNReal.ofReal (ω ^ 2) ∂S = ENNReal.ofReal (D ^ 2) * ENNReal.ofReal ι := by
    have := ward_apply hward univ MeasurableSet.univ
    rwa [Measure.restrict_univ, hI] at this
  have hint2 : Integrable (fun ω : ℝ => ω ^ 2) S := by
    refine ⟨(by fun_prop : Continuous fun ω : ℝ => ω ^ 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun ω => sq_nonneg ω)), hlin]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  refine (hint2.add (integrable_const (1 : ℝ))).mono' continuous_abs.aestronglyMeasurable
    (ae_of_all _ (fun ω => ?_))
  simp only [Real.norm_eq_abs, abs_abs, Pi.add_apply]
  nlinarith [sq_abs ω, sq_nonneg (|ω| - 1)]

/-- **The abstract inequality of thm:floor** (proof of thm:floor, in the form described in the module
docstring): for a contraction `Φ` commuting with all spectral projections,
`D · |⟨x_k, Φ e_k⟩| ≤ m_1(k)`, given `ω² dS_k = D² dI_k`. -/
theorem floor_abstract {ι : ℝ} (hι : 0 < ι) (hI : I univ = ENNReal.ofReal ι) {D : ℝ} (hD : 0 ≤ D)
    (hward : S.withDensity (fun ω => ENNReal.ofReal (ω ^ 2)) = ENNReal.ofReal (D ^ 2) • I)
    (Φ : H →L[ℂ] H) (hΦ : ‖Φ‖ ≤ 1) (hcomm : ∀ B, MeasurableSet B → Φ * P B = P B * Φ) :
    D * ‖⟪x, Φ e⟫_ℂ‖ ≤ m1 S := by
  haveI := F.isFiniteMeasure_S
  have hint := F.integrable_abs hI hward
  obtain ⟨Stot, hStot⟩ : ∃ Stot, Stot = (S univ).toReal := ⟨_, rfl⟩
  have hStot0 : 0 ≤ Stot := hStot ▸ ENNReal.toReal_nonneg
  have hm : Measurable fun ω : ℝ => |ω| := continuous_abs.measurable
  -- the main estimate for every `h > 0` and `n`
  have key : ∀ h : ℝ, 0 < h → ∀ n : ℕ,
      D * ‖⟪x, Φ e⟫_ℂ‖ ≤ m1 S + h * Stot + ι * D ^ 2 / (((n : ℝ) + 1) * h) := by
    intro h hh n
    let A : ℕ → Set ℝ := fun n => {ω | |ω| < ((n : ℝ) + 1) * h}
    let Bs : ℕ → Set ℝ := fun n => {ω | ((n : ℝ) + 1) * h ≤ |ω| ∧ |ω| < ((n : ℝ) + 2) * h}
    let T : ℕ → Set ℝ := fun n => {ω | ((n : ℝ) + 1) * h ≤ |ω|}
    have hA : ∀ n, MeasurableSet (A n) := fun n => measurableSet_lt hm measurable_const
    have hBs : ∀ n, MeasurableSet (Bs n) := fun n =>
      (measurableSet_le measurable_const hm).inter (measurableSet_lt hm measurable_const)
    have hT : ∀ n, MeasurableSet (T n) := fun n => measurableSet_le measurable_const hm
    have hAsucc : ∀ n, A (n + 1) = A n ∪ Bs n := by
      intro n; ext ω
      simp only [A, Bs, mem_setOf_eq, mem_union]
      push_cast
      constructor
      · intro hω
        by_cases h1 : |ω| < ((n : ℝ) + 1) * h
        · exact Or.inl h1
        · exact Or.inr ⟨not_lt.mp h1, by linarith⟩
      · rintro (h1 | ⟨_, h2⟩)
        · nlinarith
        · linarith
    have hABs : ∀ n, Disjoint (A n) (Bs n) := by
      intro n
      rw [Set.disjoint_left]
      intro ω h1 h2
      simp only [A, Bs, mem_setOf_eq] at h1 h2
      linarith [h2.1]
    have hAT : ∀ n, A n ∪ T n = univ := by
      intro n; ext ω
      simp only [A, T, mem_setOf_eq, mem_union, mem_univ, iff_true]
      exact lt_or_ge _ _
    have hATd : ∀ n, Disjoint (A n) (T n) := by
      intro n
      rw [Set.disjoint_left]
      intro ω h1 h2
      simp only [A, T, mem_setOf_eq] at h1 h2
      linarith
    -- shells, by induction
    have hclaim : ∀ n, D * ‖sig x e P Φ (A n)‖ ≤ ∫ ω in A n, |ω| ∂S + h * (S (A n)).toReal := by
      intro n
      induction n with
      | zero =>
        have h1 := F.shell hD hward Φ hΦ hcomm (A 0) (hA 0) h hh.le (by
          intro ω hω; simp only [A, mem_setOf_eq] at hω; push_cast at hω; linarith)
        have h2 : 0 ≤ ∫ ω in A 0, |ω| ∂S := setIntegral_nonneg (hA 0) (fun ω _ => abs_nonneg ω)
        linarith
      | succ n ih =>
        rw [hAsucc n, F.sig_union Φ (hA n) (hBs n) (hABs n),
          setIntegral_union (hABs n) (hBs n) hint.integrableOn hint.integrableOn,
          measure_union (hABs n) (hBs n), ENNReal.toReal_add (measure_ne_top _ _)
            (measure_ne_top _ _)]
        have h1 := F.shell hD hward Φ hΦ hcomm (Bs n) (hBs n) (((n : ℝ) + 2) * h)
          (by positivity) (fun ω hω => hω.2.le)
        have h2 : ((n : ℝ) + 1) * h * (S (Bs n)).toReal ≤ ∫ ω in Bs n, |ω| ∂S := by
          calc ((n : ℝ) + 1) * h * (S (Bs n)).toReal = ∫ _ in Bs n, ((n : ℝ) + 1) * h ∂S := by
                rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
            _ ≤ ∫ ω in Bs n, |ω| ∂S :=
                setIntegral_mono_on (integrable_const _).integrableOn hint.integrableOn (hBs n)
                  (fun ω hω => hω.1)
        have h3 : D * ‖sig x e P Φ (A n) + sig x e P Φ (Bs n)‖
            ≤ D * ‖sig x e P Φ (A n)‖ + D * ‖sig x e P Φ (Bs n)‖ := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hD
        nlinarith
    -- assemble
    have hsplit : ⟪x, Φ e⟫_ℂ = sig x e P Φ (A n) + sig x e P Φ (T n) := by
      rw [← F.sig_univ, ← hAT n, F.sig_union Φ (hA n) (hT n) (hATd n)]
    have htail := F.tail hι hI hD hward Φ hΦ hcomm (T n) (hT n) (((n : ℝ) + 1) * h)
      (by positivity) (fun ω hω => hω)
    have hint_le : ∫ ω in A n, |ω| ∂S ≤ m1 S :=
      setIntegral_le_integral hint (ae_of_all _ (fun ω => abs_nonneg ω))
    have hS_le : (S (A n)).toReal ≤ Stot := by
      rw [hStot]; exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
    have hclaimn := hclaim n
    have h3 : D * ‖sig x e P Φ (A n) + sig x e P Φ (T n)‖
        ≤ D * ‖sig x e P Φ (A n)‖ + D * ‖sig x e P Φ (T n)‖ := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hD
    rw [hsplit]
    have : h * (S (A n)).toReal ≤ h * Stot := mul_le_mul_of_nonneg_left hS_le hh.le
    linarith
  -- let `h → 0`, `n → ∞`
  refine le_of_forall_pos_lt_add (fun ε hε => ?_)
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = ε / (2 * (Stot + 1)) := ⟨_, rfl⟩
  have hh0 : 0 < h := by rw [hh]; positivity
  have hhS : h * Stot < ε / 2 := by
    rw [hh]
    have : 0 < Stot + 1 := by linarith
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * ι * D ^ 2 / (ε * h))
  have htl : ι * D ^ 2 / (((n : ℝ) + 1) * h) < ε / 2 := by
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have : 2 * ι * D ^ 2 < ε * h * ((n : ℝ) + 1) := by
      rw [div_lt_iff₀ (by positivity)] at hn; nlinarith
    nlinarith
  have := key h hh0 n
  linarith

end Fibre.GenFibreData

namespace LaxChain.LFibre

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {c : LConsts} {k : ℝ} {I S : Measure ℝ} (F : LFibre c H k I S)

/-- The inequality `D · |⟨x_k, Φ e_k⟩| ≤ m_1(k)` for a fibre of a Lax chain. -/
theorem floor_abstract (hI : I univ = ENNReal.ofReal c.ι) {D : ℝ} (hD : 0 ≤ D)
    (hward : S.withDensity (fun ω => ENNReal.ofReal (ω ^ 2)) = ENNReal.ofReal (D ^ 2) • I)
    (Φ : H →L[ℂ] H) (hΦ : ‖Φ‖ ≤ 1) (hcomm : ∀ B, MeasurableSet B → Φ * F.P B = F.P B * Φ) :
    D * ‖⟪F.x, Φ F.e⟫_ℂ‖ ≤ m1 S :=
  F.data.floor_abstract c.ι_pos hI hD hward Φ hΦ hcomm

end LaxChain.LFibre

end Kpz
