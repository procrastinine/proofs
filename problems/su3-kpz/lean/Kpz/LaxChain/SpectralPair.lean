import Kpz.LaxChain.Interface

/-!
# The spectral measures of two vectors

Many estimates of the charge and its current at one wavevector use only the spectral projections
`P B` of the dynamics, the charge vector `e`, the current vector `x` and their spectral measures
`S`, `I`. `GenFibreData` contains these data. It applies to every bond with a conserved
charge, whether or not there are rows that commute with the dynamics.

`GenChainData` contains the corresponding statements for all wavevectors together, with the
correlations `c_t(x)`.
-/

set_option linter.unusedSectionVars false

noncomputable section

open Real MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace Kpz.Fibre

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

/-- The fields of `Kpz.LaxChain.LChain` that are statements about the measures `I_k`, `S_k`
and the correlations `c_t(x)` alone, with the field names and statements of
`Kpz/LaxChain/Interface.lean` (`ι` stands for `c.ι`). -/
structure GenChainData (ι : ℝ) (I S : ℝ → Measure ℝ) (ct : ℝ → ℤ → ℝ) : Prop where
  /-- lem:ward: `S_k(ℝ) = 1`. -/
  S_prob : ∀ k, IsProbabilityMeasure (S k)
  /-- lem:ward for a Lax family (proof of thm:lax-family): `I_k(ℝ) = ι`. -/
  I_univ : ∀ k, I k Set.univ = ENNReal.ofReal ι
  /-- eq:ward: `ω² dS_k = D_k² dI_k` for every `k`. -/
  ward : ∀ k, (S k).withDensity (fun ω => ENNReal.ofReal (ω ^ 2))
    = ENNReal.ofReal (Dk k ^ 2) • I k
  /-- lem:measures-everywhere, last sentence, for `B = 𝗑`. -/
  extend : ∀ (U : Set ℝ) (g : ℝ≥0∞), IsOpen U → (∀ᵐ k, I k U ≤ g) → ∀ k, I k U ≤ g
  /-- Proof of thm:floor: `m_1` is continuous in `k`. -/
  m1_cont : Continuous fun k => m1 (S k)
  /-- lem:symmetries: `Σ_x (1 + x²)|c_t(x)| < ∞`. -/
  ct_summable : ∀ t, Summable fun x : ℤ => (1 + (x : ℝ) ^ 2) * |ct t x|
  /-- lem:symmetries: `Σ_x c_t(x) = 1`. -/
  ct_sum : ∀ t, ∑' x : ℤ, ct t x = 1
  /-- lem:ward, real part: `∫ cos(ωt) dS_k = Σ_x cos(kx) c_t(x)`. -/
  fourier : ∀ k t, ∫ ω, Real.cos (ω * t) ∂(S k) = ∑' x : ℤ, Real.cos (k * x) * ct t x

namespace GenFibreData

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {I S : Measure ℝ} {x e : H} {P : Set ℝ → (H →L[ℂ] H)} (F : GenFibreData H I S x e P)

include F

lemma P_idem (B : Set ℝ) (hB : MeasurableSet B) : P B * P B = P B := by
  rw [← F.P_inter B B hB hB, inter_self]

lemma norm_P_apply_le (B : Set ℝ) (hB : MeasurableSet B) (y : H) : ‖P B y‖ ≤ ‖y‖ := by
  have h1 : ⟪P B y, P B y⟫_ℂ = ⟪P B y, y⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, F.P_adj B hB, ← ContinuousLinearMap.mul_apply,
      F.P_idem B hB]
  have h2 : ‖P B y‖ ^ 2 ≤ ‖P B y‖ * ‖y‖ := by
    rw [← @inner_self_eq_norm_sq ℂ, h1]
    exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  rcases (norm_nonneg (P B y)).eq_or_lt with h | h
  · rw [← h]; exact norm_nonneg _
  · nlinarith

lemma P_empty : P ∅ = 0 := by
  have h := F.P_union ∅ ∅ MeasurableSet.empty MeasurableSet.empty (disjoint_empty _)
  rw [empty_union] at h
  exact (left_eq_add.mp h)

lemma S_univ_lt_top : S univ < ∞ := by
  rw [F.S_eq univ MeasurableSet.univ]; exact ENNReal.ofReal_lt_top

lemma isFiniteMeasure_S : IsFiniteMeasure S := ⟨F.S_univ_lt_top⟩

lemma S_toReal (B : Set ℝ) (hB : MeasurableSet B) : (S B).toReal = ‖P B e‖ ^ 2 := by
  rw [F.S_eq B hB, ENNReal.toReal_ofReal (by positivity)]

lemma I_toReal (B : Set ℝ) (hB : MeasurableSet B) : (I B).toReal = ‖P B x‖ ^ 2 := by
  rw [F.I_eq B hB, ENNReal.toReal_ofReal (by positivity)]

/-- `‖x_k‖² = ι` (from `I_k(ℝ) = ι`). -/
lemma norm_x_sq {ι : ℝ} (hι : 0 ≤ ι) (hI : I univ = ENNReal.ofReal ι) : ‖x‖ ^ 2 = ι := by
  have h := F.I_eq univ MeasurableSet.univ
  rw [hI, F.P_univ] at h
  simp only [ContinuousLinearMap.one_apply] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (by positivity) hι).mp h.symm

/-- `‖x_k‖ = √ι`. -/
lemma norm_x {ι : ℝ} (hι : 0 ≤ ι) (hI : I univ = ENNReal.ofReal ι) : ‖x‖ = Real.sqrt ι := by
  rw [← F.norm_x_sq hι hI, Real.sqrt_sq (norm_nonneg _)]

end GenFibreData

end Kpz.Fibre
