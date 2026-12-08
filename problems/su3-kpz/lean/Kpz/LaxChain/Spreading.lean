import Kpz.LaxChain.Endpoint
import Kpz.LaxChain.Floor

/-!
# Frequency tails from eq:endpoint (lem:current-moments(vi), cor:freq-tail(i))

For finite measures `S`, `I` on `ℝ` with `ω² dS = D² dI` (eq:ward) we prove the Chebyshev-type
bounds used throughout sec:spreading (`I(ℝ) = ι`; `I(ℝ) = 2` for Part I), and then, from
eq:endpoint, by a sum over the shells `e^{j-ℓ} ≤ |ω| < e^{j+1-ℓ}` (the manuscript uses dyadic
shells), for an `LChain` and for a chain of Part I:

* `first_tail` (lem:current-moments(vi) with eq:ward):
  `∫_{|ω| ≥ e^{-ℓ}} |ω| dS_k ≤ C D_k² e^{ℓ/3 + CΦ(ℓ)}` for `ℓ ≥ 1`;
* `departure_upper` (lem:current-moments(vi), last claim):
  `1 - C(k,t) = ∫(1 - cos ωt) dS_k ≤ C D_k² e^{4τ/3 + CΦ(τ)}` for `t = e^τ`, `τ ≥ 1`.

Frequencies are written `h = e^{-ℓ}` and times `t = e^τ`, so that `h^{-1/3} = e^{ℓ/3}`,
`t^{4/3} = e^{4τ/3}`, `Φ(log(1/h)) = Φ(ℓ)`.
-/

set_option linter.unusedSectionVars false

noncomputable section

open Real MeasureTheory Set Filter
open scoped ENNReal

namespace Kpz

/-! ### Measures with the Ward identity -/

section Ward

variable {S I : Measure ℝ} {D : ℝ}

/-- eq:ward on a Borel set: `∫_B ω² dS = D² I(B)`. -/
lemma setIntegral_sq_of_ward [IsFiniteMeasure S]
    (hward : S.withDensity (fun ω => ENNReal.ofReal (ω ^ 2)) = ENNReal.ofReal (D ^ 2) • I)
    (B : Set ℝ) (hB : MeasurableSet B) :
    ∫ ω in B, ω ^ 2 ∂S = D ^ 2 * (I B).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun _ => sq_nonneg _))
    ((by fun_prop : Continuous fun ω : ℝ => ω ^ 2).aestronglyMeasurable),
    LaxChain.LFibre.ward_apply hward B hB, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg D)]

end Ward

/-! ### Exponential shells -/

/-- The shell `e^{j-ℓ} ≤ |ω| < e^{j+1-ℓ}`. -/
def shell (ℓ : ℝ) (j : ℕ) : Set ℝ := {ω | Real.exp (j - ℓ) ≤ |ω| ∧ |ω| < Real.exp (j + 1 - ℓ)}

/-- The band `e^{-ℓ} ≤ |ω| < e^{n-ℓ}`. -/
def band (ℓ : ℝ) (n : ℕ) : Set ℝ := {ω | Real.exp (-ℓ) ≤ |ω| ∧ |ω| < Real.exp (n - ℓ)}

lemma measurableSet_shell (ℓ : ℝ) (j : ℕ) : MeasurableSet (shell ℓ j) :=
  (measurableSet_le measurable_const continuous_abs.measurable).inter
    (measurableSet_lt continuous_abs.measurable measurable_const)

lemma band_zero (ℓ : ℝ) : band ℓ 0 = ∅ := by
  ext ω; simp only [band, mem_setOf_eq, Nat.cast_zero, zero_sub, mem_empty_iff_false,
    iff_false, not_and, not_lt]
  exact fun h => h

lemma band_succ (ℓ : ℝ) (n : ℕ) : band ℓ (n + 1) = band ℓ n ∪ shell ℓ n := by
  ext ω
  simp only [band, shell, mem_setOf_eq, mem_union]
  push_cast
  have h0 : Real.exp (-ℓ) ≤ Real.exp (n - ℓ) :=
    Real.exp_le_exp.mpr (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  constructor
  · rintro ⟨h1, h2⟩
    by_cases h3 : |ω| < Real.exp (n - ℓ)
    · exact Or.inl ⟨h1, h3⟩
    · exact Or.inr ⟨not_lt.mp h3, h2⟩
  · have h4 : Real.exp (n - ℓ) < Real.exp (n + 1 - ℓ) := Real.exp_lt_exp.mpr (by linarith)
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, h2.trans h4⟩
    · exact ⟨h0.trans h1, h2⟩

lemma disjoint_band_shell (ℓ : ℝ) (n : ℕ) : Disjoint (band ℓ n) (shell ℓ n) := by
  rw [Set.disjoint_left]
  intro ω h1 h2
  exact absurd h2.1 (not_le.mpr h1.2)

/-- Sum over shells: if `f ≤ F j` on the `j`-th shell, `∫_{band} f dμ ≤ Σ_j F_j μ(shell_j)`. -/
lemma integral_band_le (μ : Measure ℝ) [IsFiniteMeasure μ] {f : ℝ → ℝ} (hf : Integrable f μ)
    (ℓ : ℝ) (n : ℕ) (F : ℕ → ℝ) (hF : ∀ j < n, ∀ ω ∈ shell ℓ j, f ω ≤ F j) :
    ∫ ω in band ℓ n, f ω ∂μ ≤ ∑ j ∈ Finset.range n, F j * (μ (shell ℓ j)).toReal := by
  induction n with
  | zero => simp [band_zero]
  | succ n ih =>
    rw [band_succ, setIntegral_union (disjoint_band_shell ℓ n) (measurableSet_shell ℓ n)
      hf.integrableOn hf.integrableOn, Finset.sum_range_succ]
    have h1 := ih (fun j hj => hF j (by omega))
    have h2 : ∫ ω in shell ℓ n, f ω ∂μ ≤ F n * (μ (shell ℓ n)).toReal := by
      calc ∫ ω in shell ℓ n, f ω ∂μ ≤ ∫ _ in shell ℓ n, F n ∂μ :=
            setIntegral_mono_on hf.integrableOn (integrable_const _).integrableOn
              (measurableSet_shell ℓ n) (hF n (by omega))
        _ = F n * (μ (shell ℓ n)).toReal := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
    linarith

/-- `{e^{-ℓ} ≤ |ω|} = band ℓ n ∪ {e^{n-ℓ} ≤ |ω|}`. -/
lemma upper_split (ℓ : ℝ) (n : ℕ) :
    {ω : ℝ | Real.exp (-ℓ) ≤ |ω|} = band ℓ n ∪ {ω | Real.exp (n - ℓ) ≤ |ω|} := by
  ext ω
  simp only [band, mem_setOf_eq, mem_union]
  have h0 : Real.exp (-ℓ) ≤ Real.exp (n - ℓ) :=
    Real.exp_le_exp.mpr (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  constructor
  · intro h
    by_cases h3 : |ω| < Real.exp (n - ℓ)
    · exact Or.inl ⟨h, h3⟩
    · exact Or.inr (not_lt.mp h3)
  · rintro (⟨h1, _⟩ | h1)
    · exact h1
    · exact h0.trans h1

lemma disjoint_upper_split (ℓ : ℝ) (n : ℕ) :
    Disjoint (band ℓ n) {ω : ℝ | Real.exp (n - ℓ) ≤ |ω|} := by
  rw [Set.disjoint_left]
  intro ω h1 h2
  exact absurd h2 (not_le.mpr h1.2)

lemma exp3 (a b c : ℝ) : Real.exp a * Real.exp b * Real.exp c = Real.exp (a + b + c) := by
  rw [Real.exp_add, Real.exp_add]

lemma geom_exp_le (a : ℝ) (ha : 0 < a) (n : ℕ) :
    ∑ j ∈ Finset.range n, Real.exp (-a) ^ j ≤ 1 / (1 - Real.exp (-a)) := by
  have h1 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) (Real.exp_pos (-a)).le h1
  rw [Finset.range_eq_Ico]; simpa using this

end Kpz

set_option linter.unusedSectionVars false

noncomputable section

open Real MeasureTheory Set Filter
open scoped ENNReal

namespace Kpz.LaxChain

/-! ### Measures with the Ward identity -/

section Ward

variable {S I : Measure ℝ} {D ι : ℝ}

lemma integrable_sq_of_ward [IsFiniteMeasure S] (hI : I univ = ENNReal.ofReal ι)
    (hward : S.withDensity (fun ω => ENNReal.ofReal (ω ^ 2)) = ENNReal.ofReal (D ^ 2) • I) :
    Integrable (fun ω : ℝ => ω ^ 2) S := by
  have hlin : ∫⁻ ω, ENNReal.ofReal (ω ^ 2) ∂S = ENNReal.ofReal (D ^ 2) * ENNReal.ofReal ι := by
    have := LFibre.ward_apply hward univ MeasurableSet.univ
    rwa [Measure.restrict_univ, hI] at this
  refine ⟨(by fun_prop : Continuous fun ω : ℝ => ω ^ 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun ω => sq_nonneg ω)), hlin]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

lemma integrable_abs_of_ward [IsFiniteMeasure S] (hI : I univ = ENNReal.ofReal ι)
    (hward : S.withDensity (fun ω => ENNReal.ofReal (ω ^ 2)) = ENNReal.ofReal (D ^ 2) • I) :
    Integrable (fun ω : ℝ => |ω|) S := by
  refine ((integrable_sq_of_ward hI hward).add (integrable_const (1 : ℝ))).mono'
    continuous_abs.aestronglyMeasurable (ae_of_all _ (fun ω => ?_))
  simp only [Real.norm_eq_abs, abs_abs, Pi.add_apply]
  nlinarith [sq_abs ω, sq_nonneg (|ω| - 1)]

/-- Chebyshev on a set where `|ω| ≥ M`: `S(B) ≤ D² I(B)/M²`. -/
lemma S_le_of_ward [IsFiniteMeasure S] (hI : I univ = ENNReal.ofReal ι)
    (hward : S.withDensity (fun ω => ENNReal.ofReal (ω ^ 2)) = ENNReal.ofReal (D ^ 2) • I)
    (B : Set ℝ) (hB : MeasurableSet B) (M : ℝ) (hM : 0 < M) (hBM : ∀ ω ∈ B, M ≤ |ω|) :
    (S B).toReal ≤ D ^ 2 * (I B).toReal / M ^ 2 := by
  have h1 : M ^ 2 * (S B).toReal ≤ ∫ ω in B, ω ^ 2 ∂S := by
    calc M ^ 2 * (S B).toReal = ∫ _ in B, M ^ 2 ∂S := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
      _ ≤ ∫ ω in B, ω ^ 2 ∂S :=
          setIntegral_mono_on (integrable_const _).integrableOn
            (integrable_sq_of_ward hI hward).integrableOn hB (fun ω hω => by
              have := hBM ω hω; rw [← sq_abs ω]; nlinarith)
  rw [setIntegral_sq_of_ward hward B hB] at h1
  rw [le_div_iff₀ (by positivity)]; linarith

/-- First moment on a set where `|ω| ≥ M`: `∫_B |ω| dS ≤ D² I(B)/M`. -/
lemma setIntegral_abs_le_of_ward [IsFiniteMeasure S] (hI : I univ = ENNReal.ofReal ι)
    (hward : S.withDensity (fun ω => ENNReal.ofReal (ω ^ 2)) = ENNReal.ofReal (D ^ 2) • I)
    (B : Set ℝ) (hB : MeasurableSet B) (M : ℝ) (hM : 0 < M) (hBM : ∀ ω ∈ B, M ≤ |ω|) :
    ∫ ω in B, |ω| ∂S ≤ D ^ 2 * (I B).toReal / M := by
  calc ∫ ω in B, |ω| ∂S ≤ ∫ ω in B, ω ^ 2 / M ∂S :=
        setIntegral_mono_on (integrable_abs_of_ward hI hward).integrableOn
          ((integrable_sq_of_ward hI hward).div_const M).integrableOn hB (fun ω hω => by
            have := hBM ω hω
            rw [le_div_iff₀ hM, ← sq_abs ω]; nlinarith [abs_nonneg ω])
    _ = (∫ ω in B, ω ^ 2 ∂S) / M := integral_div M _
    _ = D ^ 2 * (I B).toReal / M := by rw [setIntegral_sq_of_ward hward B hB]

end Ward

/-! ### eq:endpoint in exponential form -/

/-- eq:endpoint with `v = e^{-ℓ}`: `I_k([-e^{-ℓ}, e^{-ℓ}]) ≤ C e^{-2ℓ/3 + CΦ(ℓ)}` for `ℓ ≥ 1`. -/
theorem endpoint_exp (c : LConsts) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : LChain c H) (k ℓ : ℝ), 1 ≤ ℓ →
      (X.I k (Icc (-Real.exp (-ℓ)) (Real.exp (-ℓ)))).toReal
        ≤ C * Real.exp (-(2 / 3) * ℓ + C * Phi ℓ) := by
  obtain ⟨C, hC, hend⟩ := endpoint c
  refine ⟨C, hC, ?_⟩
  intro H _ _ _ X k ℓ hℓ
  have h := hend H X k (Real.exp (-ℓ)) (Real.exp_pos _) (Real.exp_le_exp.mpr (by linarith))
  rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp, Real.rpow_def_of_pos (Real.exp_pos _),
    Real.log_exp, mul_assoc, ← Real.exp_add] at h
  convert h using 3; ring

/-- The `j`-th shell inside `[-e^{-1}, e^{-1}]`: eq:endpoint bounds its `I_k`-measure. -/
lemma I_shell_le {c : LConsts} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (X : LChain c H) {C : ℝ} (hC : 0 ≤ C)
    (hend : ∀ k ℓ : ℝ, 1 ≤ ℓ →
      (X.I k (Icc (-Real.exp (-ℓ)) (Real.exp (-ℓ)))).toReal
        ≤ C * Real.exp (-(2 / 3) * ℓ + C * Phi ℓ))
    (k ℓ : ℝ) (j : ℕ) (hj : (j : ℝ) + 2 ≤ ℓ) :
    (X.I k (shell ℓ j)).toReal ≤ C * Real.exp (-(2 / 3) * (ℓ - j - 1) + C * Phi ℓ) := by
  have hfin : X.I k (Icc (-Real.exp (-(ℓ - j - 1))) (Real.exp (-(ℓ - j - 1)))) ≠ ⊤ :=
    ne_top_of_le_ne_top (b := X.I k univ) (by rw [X.I_univ]; simp) (measure_mono (subset_univ _))
  have hsub : shell ℓ j ⊆ Icc (-Real.exp (-(ℓ - j - 1))) (Real.exp (-(ℓ - j - 1))) := by
    intro ω hω
    have h2 := hω.2
    rw [show (j : ℝ) + 1 - ℓ = -(ℓ - j - 1) by ring] at h2
    exact ⟨by linarith [neg_abs_le ω], by linarith [le_abs_self ω]⟩
  have h1 := hend k (ℓ - j - 1) (by linarith)
  have hΦ : Phi (ℓ - j - 1) ≤ Phi ℓ := Phi_mono (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) j])
  calc (X.I k (shell ℓ j)).toReal
      ≤ (X.I k (Icc (-Real.exp (-(ℓ - j - 1))) (Real.exp (-(ℓ - j - 1))))).toReal :=
        ENNReal.toReal_mono hfin (measure_mono hsub)
    _ ≤ C * Real.exp (-(2 / 3) * (ℓ - j - 1) + C * Phi (ℓ - j - 1)) := h1
    _ ≤ C * Real.exp (-(2 / 3) * (ℓ - j - 1) + C * Phi ℓ) := by
        gcongr

/-- `S_k` of the `j`-th shell: `S_k(shell_j) ≤ D_k² I_k(shell_j) e^{2(ℓ-j)}`. -/
lemma S_shell_le {c : LConsts} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (X : LChain c H) (k ℓ : ℝ) (j : ℕ) :
    (X.S k (shell ℓ j)).toReal ≤ Dk k ^ 2 * (X.I k (shell ℓ j)).toReal * Real.exp (2 * (ℓ - j)) := by
  haveI := X.S_prob k
  have h := S_le_of_ward (X.I_univ k) (X.ward k) (shell ℓ j) (measurableSet_shell ℓ j)
    (Real.exp (j - ℓ)) (Real.exp_pos _) (fun ω hω => hω.1)
  have he : Real.exp (2 * (ℓ - j)) = 1 / Real.exp (j - ℓ) ^ 2 := by
    rw [sq, ← Real.exp_add, one_div, ← Real.exp_neg]; ring_nf
  calc (X.S k (shell ℓ j)).toReal ≤ Dk k ^ 2 * (X.I k (shell ℓ j)).toReal / Real.exp (j - ℓ) ^ 2 := h
    _ = Dk k ^ 2 * (X.I k (shell ℓ j)).toReal * Real.exp (2 * (ℓ - j)) := by rw [he]; ring

lemma I_toReal_le_iota {c : LConsts} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (X : LChain c H) (k : ℝ) (B : Set ℝ) : (X.I k B).toReal ≤ c.ι := by
  have h : X.I k B ≤ ENNReal.ofReal c.ι := X.I_univ k ▸ measure_mono (subset_univ B)
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rwa [ENNReal.toReal_ofReal c.ι_pos.le] at this

/-- **First-moment tail** (from lem:current-moments(vi) and eq:ward): for `ℓ ≥ 1`,
`∫_{|ω| ≥ e^{-ℓ}} |ω| dS_k ≤ C D_k² e^{ℓ/3 + CΦ(ℓ)}`, for every `k`. -/
theorem first_tail (c : LConsts) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : LChain c H) (k ℓ : ℝ), 1 ≤ ℓ →
      ∫ ω in {ω | Real.exp (-ℓ) ≤ |ω|}, |ω| ∂(X.S k)
        ≤ C * Dk k ^ 2 * Real.exp (ℓ / 3 + C * Phi ℓ) := by
  obtain ⟨Ce, hCe, hend⟩ := endpoint_exp c
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 1 / (1 - Real.exp (-(1 / 3))) := ⟨_, rfl⟩
  have hG0 : 0 < G := by
    rw [hG]; have : Real.exp (-(1 / 3)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have : 0 < 1 - Real.exp (-(1 / 3)) := by linarith
    positivity
  obtain ⟨Cf, hCf⟩ : ∃ Cf : ℝ, Cf = max Ce (Ce * Real.exp (5 / 3) * G + c.ι * Real.exp 2) :=
    ⟨_, rfl⟩
  have hCf1 : Ce ≤ Cf := hCf ▸ le_max_left _ _
  have hCf2 : Ce * Real.exp (5 / 3) * G + c.ι * Real.exp 2 ≤ Cf := hCf ▸ le_max_right _ _
  refine ⟨Cf, hCe.trans hCf1, ?_⟩
  intro H _ _ _ X k ℓ hℓ
  have hι := c.ι_pos
  haveI := X.S_prob k
  have hint := integrable_abs_of_ward (X.I_univ k) (X.ward k)
  have hD2 : 0 ≤ Dk k ^ 2 := sq_nonneg _
  have hΦ0 := Phi_nonneg ℓ
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊ℓ - 1⌋₊ := ⟨_, rfl⟩
  have hn1 : (n : ℝ) ≤ ℓ - 1 := hn ▸ Nat.floor_le (by linarith)
  have hn2 : ℓ - 1 < (n : ℝ) + 1 := hn ▸ Nat.lt_floor_add_one _
  have hmR : MeasurableSet {ω : ℝ | Real.exp (n - ℓ) ≤ |ω|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  rw [upper_split ℓ n, setIntegral_union (disjoint_upper_split ℓ n) hmR hint.integrableOn
    hint.integrableOn]
  -- the band
  have hband := integral_band_le (X.S k) hint ℓ n (fun j => Real.exp (j + 1 - ℓ))
    (fun j _ ω hω => hω.2.le)
  have hterm : ∀ j ∈ Finset.range n, Real.exp (j + 1 - ℓ) * (X.S k (shell ℓ j)).toReal
      ≤ Dk k ^ 2 * Ce * Real.exp (ℓ / 3 + 5 / 3 + Ce * Phi ℓ) * Real.exp (-(1 / 3)) ^ j := by
    intro j hj
    have hj' : (j : ℝ) + 2 ≤ ℓ := by
      have : (j : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.mp hj
      linarith
    have h1 := S_shell_le X k ℓ j
    have h2 := I_shell_le X hCe (hend H X) k ℓ j hj'
    calc Real.exp (j + 1 - ℓ) * (X.S k (shell ℓ j)).toReal
        ≤ Real.exp (j + 1 - ℓ) * (Dk k ^ 2 * (Ce * Real.exp (-(2 / 3) * (ℓ - j - 1) + Ce * Phi ℓ))
            * Real.exp (2 * (ℓ - j))) := by
          gcongr
          exact h1.trans (by gcongr)
      _ = Dk k ^ 2 * Ce * (Real.exp (j + 1 - ℓ) * Real.exp (-(2 / 3) * (ℓ - j - 1) + Ce * Phi ℓ)
            * Real.exp (2 * (ℓ - j))) := by ring
      _ = Dk k ^ 2 * Ce * (Real.exp (ℓ / 3 + 5 / 3 + Ce * Phi ℓ) * Real.exp (j * (-(1 / 3)))) := by
          rw [exp3, ← Real.exp_add]; congr 2; ring
      _ = Dk k ^ 2 * Ce * Real.exp (ℓ / 3 + 5 / 3 + Ce * Phi ℓ) * Real.exp (-(1 / 3)) ^ j := by
          rw [Real.exp_nat_mul]; ring
  have hsum := geom_exp_le (1 / 3) (by norm_num) n
  rw [← hG] at hsum
  have hbandB : ∫ ω in band ℓ n, |ω| ∂(X.S k)
      ≤ Dk k ^ 2 * Ce * Real.exp (ℓ / 3 + 5 / 3 + Ce * Phi ℓ) * G := by
    refine hband.trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  -- the rest
  have hrest : ∫ ω in {ω : ℝ | Real.exp (n - ℓ) ≤ |ω|}, |ω| ∂(X.S k)
      ≤ Dk k ^ 2 * c.ι * Real.exp 2 := by
    have h1 := setIntegral_abs_le_of_ward (X.I_univ k) (X.ward k) _ hmR (Real.exp (n - ℓ))
      (Real.exp_pos _) (fun ω hω => hω)
    have h2 := I_toReal_le_iota X k {ω : ℝ | Real.exp (n - ℓ) ≤ |ω|}
    have h3 : 1 / Real.exp (n - ℓ) ≤ Real.exp 2 := by
      rw [one_div, ← Real.exp_neg]; exact Real.exp_le_exp.mpr (by linarith)
    calc ∫ ω in {ω : ℝ | Real.exp (n - ℓ) ≤ |ω|}, |ω| ∂(X.S k)
        ≤ Dk k ^ 2 * (X.I k {ω : ℝ | Real.exp (n - ℓ) ≤ |ω|}).toReal / Real.exp (n - ℓ) := h1
      _ = Dk k ^ 2 * (X.I k {ω : ℝ | Real.exp (n - ℓ) ≤ |ω|}).toReal * (1 / Real.exp (n - ℓ)) := by
          ring
      _ ≤ Dk k ^ 2 * c.ι * Real.exp 2 := by gcongr
  -- combine
  have hE1 : Real.exp (ℓ / 3 + 5 / 3 + Ce * Phi ℓ)
      ≤ Real.exp (5 / 3) * Real.exp (ℓ / 3 + Cf * Phi ℓ) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right hCf1 hΦ0
    linarith
  have hE2 : 1 ≤ Real.exp (ℓ / 3 + Cf * Phi ℓ) :=
    Real.one_le_exp (by have := mul_nonneg (hCe.trans hCf1) hΦ0; linarith)
  have hEpos := Real.exp_pos (ℓ / 3 + Cf * Phi ℓ)
  calc ∫ ω in band ℓ n, |ω| ∂(X.S k) + ∫ ω in {ω : ℝ | Real.exp (n - ℓ) ≤ |ω|}, |ω| ∂(X.S k)
      ≤ Dk k ^ 2 * Ce * (Real.exp (5 / 3) * Real.exp (ℓ / 3 + Cf * Phi ℓ)) * G
        + Dk k ^ 2 * c.ι * Real.exp 2 * Real.exp (ℓ / 3 + Cf * Phi ℓ) := by
        have e1 : Dk k ^ 2 * Ce * Real.exp (ℓ / 3 + 5 / 3 + Ce * Phi ℓ) * G
            ≤ Dk k ^ 2 * Ce * (Real.exp (5 / 3) * Real.exp (ℓ / 3 + Cf * Phi ℓ)) * G := by
          gcongr
        have e2 : Dk k ^ 2 * c.ι * Real.exp 2 ≤ Dk k ^ 2 * c.ι * Real.exp 2 * Real.exp (ℓ / 3 + Cf * Phi ℓ) :=
          le_mul_of_one_le_right (by positivity) hE2
        linarith
    _ = (Ce * Real.exp (5 / 3) * G + c.ι * Real.exp 2) * Dk k ^ 2 * Real.exp (ℓ / 3 + Cf * Phi ℓ) := by
        ring
    _ ≤ Cf * Dk k ^ 2 * Real.exp (ℓ / 3 + Cf * Phi ℓ) := by gcongr

/-- **lem:current-moments(vi), last claim**: for `t = e^τ`, `τ ≥ 1`,
`1 - C(k,t) = ∫ (1 - cos ωt) dS_k ≤ C D_k² t^{4/3} e^{CΦ(log t)}`, for every `k`. -/
theorem departure_upper (c : LConsts) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : LChain c H) (k τ : ℝ), 1 ≤ τ →
      ∫ ω, (1 - Real.cos (ω * Real.exp τ)) ∂(X.S k)
        ≤ C * Dk k ^ 2 * Real.exp (4 / 3 * τ + C * Phi τ) := by
  obtain ⟨Ce, hCe, hend⟩ := endpoint_exp c
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 1 / (1 - Real.exp (-(4 / 3))) := ⟨_, rfl⟩
  have hG0 : 0 < G := by
    rw [hG]; have : Real.exp (-(4 / 3)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have : 0 < 1 - Real.exp (-(4 / 3)) := by linarith
    positivity
  obtain ⟨Cf, hCf⟩ : ∃ Cf : ℝ,
      Cf = max Ce (Ce / 2 + 2 * Ce * Real.exp (2 / 3) * G + 2 * c.ι * Real.exp 4) := ⟨_, rfl⟩
  have hCf1 : Ce ≤ Cf := hCf ▸ le_max_left _ _
  have hCf2 : Ce / 2 + 2 * Ce * Real.exp (2 / 3) * G + 2 * c.ι * Real.exp 4 ≤ Cf :=
    hCf ▸ le_max_right _ _
  refine ⟨Cf, hCe.trans hCf1, ?_⟩
  intro H _ _ _ X k τ hτ
  have hι := c.ι_pos
  haveI := X.S_prob k
  have hD2 : 0 ≤ Dk k ^ 2 := sq_nonneg _
  have hΦ0 := Phi_nonneg τ
  obtain ⟨t, ht⟩ : ∃ t, t = Real.exp τ := ⟨_, rfl⟩
  rw [← ht]
  have hf : Integrable (fun ω : ℝ => 1 - Real.cos (ω * t)) (X.S k) :=
    (integrable_const (2 : ℝ)).mono' (by fun_prop) (ae_of_all _ (fun ω => by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [Real.cos_le_one (ω * t), Real.neg_one_le_cos (ω * t)]))
  have hf2 : ∀ ω : ℝ, 1 - Real.cos (ω * t) ≤ 2 := fun ω => by
    linarith [Real.neg_one_le_cos (ω * t)]
  have hsq := integrable_sq_of_ward (X.I_univ k) (X.ward k)
  obtain ⟨A, hA⟩ : ∃ A : Set ℝ, A = {ω | |ω| < Real.exp (-τ)} := ⟨_, rfl⟩
  have hAm : MeasurableSet A := hA ▸ measurableSet_lt continuous_abs.measurable measurable_const
  have hAc : Aᶜ = {ω : ℝ | Real.exp (-τ) ≤ |ω|} := by ext ω; simp [hA, not_lt]
  rw [← integral_add_compl hAm hf, hAc]
  -- low frequencies
  have hlow : ∫ ω in A, (1 - Real.cos (ω * t)) ∂(X.S k)
      ≤ Ce / 2 * Dk k ^ 2 * Real.exp (4 / 3 * τ + Ce * Phi τ) := by
    have h1 : ∫ ω in A, (1 - Real.cos (ω * t)) ∂(X.S k) ≤ ∫ ω in A, t ^ 2 / 2 * ω ^ 2 ∂(X.S k) :=
      setIntegral_mono_on hf.integrableOn (hsq.const_mul _).integrableOn hAm (fun ω _ => by
        have := Real.one_sub_sq_div_two_le_cos (x := ω * t); nlinarith)
    have h2 : (X.I k A).toReal ≤ Ce * Real.exp (-(2 / 3) * τ + Ce * Phi τ) := by
      have hsub : A ⊆ Icc (-Real.exp (-τ)) (Real.exp (-τ)) := by
        intro ω hω; rw [hA] at hω
        have hω' : |ω| < Real.exp (-τ) := hω
        exact ⟨by linarith [neg_abs_le ω, hω'.le], by linarith [le_abs_self ω, hω'.le]⟩
      have hfin : X.I k (Icc (-Real.exp (-τ)) (Real.exp (-τ))) ≠ ⊤ :=
        ne_top_of_le_ne_top (b := X.I k univ) (by rw [X.I_univ]; simp)
          (measure_mono (subset_univ _))
      exact (ENNReal.toReal_mono hfin (measure_mono hsub)).trans (hend H X k τ hτ)
    rw [integral_const_mul, setIntegral_sq_of_ward (X.ward k) A hAm] at h1
    have ht2 : t ^ 2 = Real.exp (2 * τ) := by rw [ht, sq, ← Real.exp_add]; ring_nf
    calc ∫ ω in A, (1 - Real.cos (ω * t)) ∂(X.S k)
        ≤ t ^ 2 / 2 * (Dk k ^ 2 * (X.I k A).toReal) := h1
      _ ≤ t ^ 2 / 2 * (Dk k ^ 2 * (Ce * Real.exp (-(2 / 3) * τ + Ce * Phi τ))) := by gcongr
      _ = Ce / 2 * Dk k ^ 2 * (Real.exp (2 * τ) * Real.exp (-(2 / 3) * τ + Ce * Phi τ)) := by
          rw [ht2]; ring
      _ = Ce / 2 * Dk k ^ 2 * Real.exp (4 / 3 * τ + Ce * Phi τ) := by
          rw [← Real.exp_add]; congr 2; ring
  -- high frequencies: band and rest
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊τ - 1⌋₊ := ⟨_, rfl⟩
  have hn1 : (n : ℝ) ≤ τ - 1 := hn ▸ Nat.floor_le (by linarith)
  have hn2 : τ - 1 < (n : ℝ) + 1 := hn ▸ Nat.lt_floor_add_one _
  have hmR : MeasurableSet {ω : ℝ | Real.exp (n - τ) ≤ |ω|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  rw [upper_split τ n, setIntegral_union (disjoint_upper_split τ n) hmR hf.integrableOn
    hf.integrableOn]
  have hband := integral_band_le (X.S k) hf τ n (fun _ => 2) (fun j _ ω _ => hf2 ω)
  have hterm : ∀ j ∈ Finset.range n, 2 * (X.S k (shell τ j)).toReal
      ≤ 2 * Dk k ^ 2 * Ce * Real.exp (4 / 3 * τ + 2 / 3 + Ce * Phi τ) * Real.exp (-(4 / 3)) ^ j := by
    intro j hj
    have hj' : (j : ℝ) + 2 ≤ τ := by
      have : (j : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.mp hj
      linarith
    have h1 := S_shell_le X k τ j
    have h2 := I_shell_le X hCe (hend H X) k τ j hj'
    calc 2 * (X.S k (shell τ j)).toReal
        ≤ 2 * (Dk k ^ 2 * (Ce * Real.exp (-(2 / 3) * (τ - j - 1) + Ce * Phi τ))
            * Real.exp (2 * (τ - j))) := by
          gcongr
          exact h1.trans (by gcongr)
      _ = 2 * Dk k ^ 2 * Ce * (Real.exp (-(2 / 3) * (τ - j - 1) + Ce * Phi τ)
            * Real.exp (2 * (τ - j))) := by ring
      _ = 2 * Dk k ^ 2 * Ce * (Real.exp (4 / 3 * τ + 2 / 3 + Ce * Phi τ)
            * Real.exp (j * (-(4 / 3)))) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ = 2 * Dk k ^ 2 * Ce * Real.exp (4 / 3 * τ + 2 / 3 + Ce * Phi τ) * Real.exp (-(4 / 3)) ^ j := by
          rw [Real.exp_nat_mul]; ring
  have hsum := geom_exp_le (4 / 3) (by norm_num) n
  rw [← hG] at hsum
  have hbandB : ∫ ω in band τ n, (1 - Real.cos (ω * t)) ∂(X.S k)
      ≤ 2 * Dk k ^ 2 * Ce * Real.exp (4 / 3 * τ + 2 / 3 + Ce * Phi τ) * G := by
    refine hband.trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  have hrest : ∫ ω in {ω : ℝ | Real.exp (n - τ) ≤ |ω|}, (1 - Real.cos (ω * t)) ∂(X.S k)
      ≤ 2 * c.ι * Real.exp 4 * Dk k ^ 2 := by
    have h1 : ∫ ω in {ω : ℝ | Real.exp (n - τ) ≤ |ω|}, (1 - Real.cos (ω * t)) ∂(X.S k)
        ≤ 2 * (X.S k {ω : ℝ | Real.exp (n - τ) ≤ |ω|}).toReal := by
      calc _ ≤ ∫ _ in {ω : ℝ | Real.exp (n - τ) ≤ |ω|}, (2 : ℝ) ∂(X.S k) :=
            setIntegral_mono_on hf.integrableOn (integrable_const _).integrableOn hmR
              (fun ω _ => hf2 ω)
        _ = 2 * (X.S k {ω : ℝ | Real.exp (n - τ) ≤ |ω|}).toReal := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
    have h2 := S_le_of_ward (X.I_univ k) (X.ward k) _ hmR (Real.exp (n - τ)) (Real.exp_pos _)
      (fun ω hω => hω)
    have h3 := I_toReal_le_iota X k {ω : ℝ | Real.exp (n - τ) ≤ |ω|}
    have h4 : 1 / Real.exp (n - τ) ^ 2 ≤ Real.exp 4 := by
      rw [sq, ← Real.exp_add, one_div, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    calc _ ≤ 2 * (X.S k {ω : ℝ | Real.exp (n - τ) ≤ |ω|}).toReal := h1
      _ ≤ 2 * (Dk k ^ 2 * (X.I k {ω : ℝ | Real.exp (n - τ) ≤ |ω|}).toReal / Real.exp (n - τ) ^ 2) := by
          gcongr
      _ = 2 * Dk k ^ 2 * (X.I k {ω : ℝ | Real.exp (n - τ) ≤ |ω|}).toReal
            * (1 / Real.exp (n - τ) ^ 2) := by ring
      _ ≤ 2 * Dk k ^ 2 * c.ι * Real.exp 4 := by gcongr
      _ = 2 * c.ι * Real.exp 4 * Dk k ^ 2 := by ring
  -- combine
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (4 / 3 * τ + Cf * Phi τ) := ⟨_, rfl⟩
  have hE0 : 0 < E := hE ▸ Real.exp_pos _
  have hE1 : 1 ≤ E := hE ▸ Real.one_le_exp (by have := mul_nonneg (hCe.trans hCf1) hΦ0; linarith)
  have hE2 : Real.exp (4 / 3 * τ + Ce * Phi τ) ≤ E := by
    rw [hE]; apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right hCf1 hΦ0; linarith
  have hE3 : Real.exp (4 / 3 * τ + 2 / 3 + Ce * Phi τ) ≤ Real.exp (2 / 3) * E := by
    rw [hE, ← Real.exp_add]; apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right hCf1 hΦ0; linarith
  rw [← hE]
  have e1 : Ce / 2 * Dk k ^ 2 * Real.exp (4 / 3 * τ + Ce * Phi τ) ≤ Ce / 2 * Dk k ^ 2 * E := by
    gcongr
  have e2 : 2 * Dk k ^ 2 * Ce * Real.exp (4 / 3 * τ + 2 / 3 + Ce * Phi τ) * G
      ≤ 2 * Dk k ^ 2 * Ce * (Real.exp (2 / 3) * E) * G := by gcongr
  have e3 : 2 * c.ι * Real.exp 4 * Dk k ^ 2 ≤ 2 * c.ι * Real.exp 4 * Dk k ^ 2 * E :=
    le_mul_of_one_le_right (by positivity) hE1
  have e4 : (Ce / 2 + 2 * Ce * Real.exp (2 / 3) * G + 2 * c.ι * Real.exp 4) * Dk k ^ 2 * E
      ≤ Cf * Dk k ^ 2 * E := by gcongr
  nlinarith

end Kpz.LaxChain

/-! ### The chains of Part I -/

namespace Kpz

section Ward

variable {S I : Measure ℝ} {D : ℝ}

lemma integrable_sq_of_ward [IsFiniteMeasure S] (hI : I univ = 2)
    (hward : S.withDensity (fun ω => ENNReal.ofReal (ω ^ 2)) = ENNReal.ofReal (D ^ 2) • I) :
    Integrable (fun ω : ℝ => ω ^ 2) S :=
  LaxChain.integrable_sq_of_ward (ι := 2) (by rw [hI, ENNReal.ofReal_ofNat]) hward

lemma integrable_abs_of_ward [IsFiniteMeasure S] (hI : I univ = 2)
    (hward : S.withDensity (fun ω => ENNReal.ofReal (ω ^ 2)) = ENNReal.ofReal (D ^ 2) • I) :
    Integrable (fun ω : ℝ => |ω|) S :=
  LaxChain.integrable_abs_of_ward (ι := 2) (by rw [hI, ENNReal.ofReal_ofNat]) hward

/-- Chebyshev on a set where `|ω| ≥ M`: `S(B) ≤ D² I(B)/M²`. -/
lemma S_le_of_ward [IsFiniteMeasure S] (hI : I univ = 2)
    (hward : S.withDensity (fun ω => ENNReal.ofReal (ω ^ 2)) = ENNReal.ofReal (D ^ 2) • I)
    (B : Set ℝ) (hB : MeasurableSet B) (M : ℝ) (hM : 0 < M) (hBM : ∀ ω ∈ B, M ≤ |ω|) :
    (S B).toReal ≤ D ^ 2 * (I B).toReal / M ^ 2 :=
  LaxChain.S_le_of_ward (ι := 2) (by rw [hI, ENNReal.ofReal_ofNat]) hward B hB M hM hBM

end Ward

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- eq:endpoint with `v = e^{-ℓ}` for a chain of Part I. -/
theorem endpoint_exp (c : Consts) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : Chain c H) (k ℓ : ℝ), 1 ≤ ℓ →
      (X.I k (Icc (-Real.exp (-ℓ)) (Real.exp (-ℓ)))).toReal
        ≤ C * Real.exp (-(2 / 3) * ℓ + C * Phi ℓ) := by
  obtain ⟨C, hC0, h⟩ := LaxChain.endpoint_exp (LaxChain.toL c)
  exact ⟨C, hC0, fun H _ _ _ X => h H X.toL⟩

/-- The `j`-th shell inside `[-e^{-1}, e^{-1}]` for a chain of Part I. -/
lemma I_shell_le {c : Consts} {C : ℝ} (hC : 0 ≤ C)
    (hend : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : Chain c H) (k ℓ : ℝ), 1 ≤ ℓ →
      (X.I k (Icc (-Real.exp (-ℓ)) (Real.exp (-ℓ)))).toReal
        ≤ C * Real.exp (-(2 / 3) * ℓ + C * Phi ℓ))
    (X : Chain c H) (k ℓ : ℝ) (j : ℕ) (hj : (j : ℝ) + 2 ≤ ℓ) :
    (X.I k (shell ℓ j)).toReal ≤ C * Real.exp (-(2 / 3) * (ℓ - j - 1) + C * Phi ℓ) :=
  LaxChain.I_shell_le X.toL hC (hend H X) k ℓ j hj

/-- `S_k(shell_j) ≤ D_k² I_k(shell_j) e^{2(ℓ-j)}` for a chain of Part I. -/
lemma S_shell_le {c : Consts} (X : Chain c H) (k ℓ : ℝ) (j : ℕ) :
    (X.S k (shell ℓ j)).toReal ≤ Dk k ^ 2 * (X.I k (shell ℓ j)).toReal * Real.exp (2 * (ℓ - j)) :=
  LaxChain.S_shell_le X.toL k ℓ j

lemma I_toReal_le_two {c : Consts} (X : Chain c H) (k : ℝ) (B : Set ℝ) : (X.I k B).toReal ≤ 2 :=
  LaxChain.I_toReal_le_iota X.toL k B

/-- **First-moment tail** (proof of thm:freq-moments) for a chain of Part I. -/
theorem first_tail (c : Consts) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : Chain c H) (k ℓ : ℝ), 1 ≤ ℓ →
      ∫ ω in {ω | Real.exp (-ℓ) ≤ |ω|}, |ω| ∂(X.S k)
        ≤ C * Dk k ^ 2 * Real.exp (ℓ / 3 + C * Phi ℓ) := by
  obtain ⟨C, hC0, h⟩ := LaxChain.first_tail (LaxChain.toL c)
  exact ⟨C, hC0, fun H _ _ _ X => h H X.toL⟩

/-- **lem:current-moments(vi), last claim** for a chain of Part I. -/
theorem departure_upper (c : Consts) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : Chain c H) (k τ : ℝ), 1 ≤ τ →
      ∫ ω, (1 - Real.cos (ω * Real.exp τ)) ∂(X.S k)
        ≤ C * Dk k ^ 2 * Real.exp (4 / 3 * τ + C * Phi τ) := by
  obtain ⟨C, hC0, h⟩ := LaxChain.departure_upper (LaxChain.toL c)
  exact ⟨C, hC0, fun H _ _ _ X => h H X.toL⟩

end Kpz
