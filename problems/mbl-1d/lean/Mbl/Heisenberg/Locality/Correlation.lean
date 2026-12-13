module

public import Mbl.Heisenberg.Locality.Limit
public import Mbl.Heisenberg.Locality.Truncation

/-!
# Exponential spatial decay at each fixed time

Under the product trace an evolved spin has zero correlation with a
spin outside a truncation of the evolution. The truncation estimate thus
proves spatial decay and the thermodynamic limit with constants uniform
over the field profile, including profiles with unbounded entries.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.LateTime
open scoped Matrix.Norms.L2Operator

open Filter
open scoped Topology

variable {Λ Γ : Finset ℤ}

theorem abs_normalizedTrace_le (A : Op Λ) : |normalizedTrace A| ≤ ‖A‖ := by
  rw [normalizedTrace, abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ Fintype.card (Config Λ)),
      div_le_iff₀ (by positivity), Matrix.trace, Complex.re_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ ‖A‖ (fun x _ =>
    (Complex.abs_re_le_norm _).trans (entry_le_opNorm A x x))).trans_eq ?_
  rw [card_univ, nsmul_eq_mul, mul_comm]

private theorem abs_normalizedTrace_Z_le (A : Op Λ) (i : ℤ) :
    |normalizedTrace (Z Λ i * A)| ≤ ‖A‖ := by
  refine (abs_normalizedTrace_le _).trans ((norm_mul_le _ _).trans ?_)
  exact mul_le_of_le_one_left (norm_nonneg _) (Z_norm_le _ _)

theorem normalizedTrace_Z_embed (h : Λ ⊆ Γ) (A : Op Λ) (i : ℤ) :
    normalizedTrace (Z Γ i * embed h A) = normalizedTrace (Z Λ i * A) := by
  by_cases h₀ : i ∈ Λ
  · rw [← embed_Z h h₀, ← map_mul, normalizedTrace_embed]
  · rw [normalizedTrace_Z_mul (embed_supported h A) h₀,
      normalizedTrace_Z_mul (Supported.volume A) h₀]

theorem finiteCorr_le_one (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (i j : ℤ) (t : ℝ) :
    |finiteCorr Λ W ω i j t| ≤ 1 := by
  refine (abs_normalizedTrace_Z_le _ _).trans ?_
  rw [orbit_norm (H_selfAdjoint _ _ _)]
  exact Z_norm_le _ _

theorem finiteCorr_continuous (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (i j : ℤ) :
    Continuous (finiteCorr Λ W ω i j) := by
  have h : Continuous (orbit (H Λ W ω) (Z Λ j)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (mixedOrbit_hasDerivAt (H_selfAdjoint Λ W ω) (H Λ W ω) (Z Λ j) t).continuousAt
  have ht := (Matrix.traceLinearMap (Config Λ) ℝ ℂ).toContinuousLinearMap.continuous
  exact (Complex.continuous_re.comp (ht.comp (continuous_const.mul h))).div_const _

open Locality

theorem finiteCorr_truncate (Γ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (i j : ℤ)
    (t : ℝ) (n : ℕ) :
    |finiteCorr Γ W ω i j t - finiteCorr (Γ ∩ window j j n) W ω i j t| ≤
      2 * Real.exp (8 * |t|) * (1/2 : ℝ)^n := by
  let Λ := Γ ∩ window j j n
  have k : Λ ⊆ Γ := inter_subset_left
  by_cases hj : j ∈ Γ
  · have hj' : j ∈ Λ := mem_inter.mpr ⟨hj,mem_window.mpr (by omega)⟩
    have h : ({j} : Finset ℤ) ⊆ Λ := singleton_subset_iff.mpr hj'
    have hs : ({j} : Finset ℤ) ⊆ Icc j j := by simp
    have hr := truncate_orbit hs W ω (Z {j} j) n h k rfl t
    rw [embed_Z _ (mem_singleton_self _), embed_Z _ (mem_singleton_self _)] at hr
    change |finiteCorr Γ W ω i j t - finiteCorr Λ W ω i j t| ≤ _
    rw [finiteCorr, finiteCorr, ← normalizedTrace_Z_embed k]
    have he (A B : Op Γ) : normalizedTrace A - normalizedTrace B = normalizedTrace (A - B) := by
      simp [normalizedTrace, sub_div]
    rw [he, ← mul_sub]
    refine (abs_normalizedTrace_Z_le _ _).trans (hr.trans ?_)
    rw [mul_right_comm 2 (Real.exp _) (_ ^ n)]
    gcongr
    exact mul_le_of_le_one_right (by norm_num) (Z_norm_le _ _)
  · have hj' : j ∉ Λ := fun hi => hj (k hi)
    change |finiteCorr Γ W ω i j t - finiteCorr Λ W ω i j t| ≤ _
    simp only [finiteCorr, Z, dite_eq_right hj, dite_eq_right hj', orbit, mixedOrbit,
      mul_zero, zero_mul, normalizedTrace, trace_zero, Complex.zero_re, zero_div, sub_zero,
      abs_zero]
    positivity

theorem finiteCorr_decay (Γ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (i j : ℤ) (t : ℝ) :
    |finiteCorr Γ W ω i j t| ≤ 4 * Real.exp (8 * |t|) * (1/2 : ℝ)^(i-j).natAbs := by
  cases he : (i-j).natAbs with
  | zero =>
    rw [pow_zero, mul_one]
    have h : 1 ≤ Real.exp (8*|t|) := Real.one_le_exp_iff.mpr (by positivity)
    exact (finiteCorr_le_one Γ W ω i j t).trans (by linarith)
  | succ n =>
    have hi : i ∉ Γ ∩ window j j n := by simp only [mem_inter, mem_window]; omega
    have h := finiteCorr_truncate Γ W ω i j t n
    have h₀ : finiteCorr (Γ ∩ window j j n) W ω i j t = 0 :=
      normalizedTrace_Z_mul (Supported.volume _) hi
    rw [h₀, sub_zero] at h
    refine h.trans_eq ?_
    rw [pow_succ]
    ring

theorem finiteCorr_local (W : ℝ) (ω : ℤ → ℝ) (i j : ℤ) :
    LocalApprox (fun Γ => finiteCorr Γ W ω i j) (window j j) 2 := by
  intro n Γ hΓ t
  simpa only [inter_eq_right.mpr hΓ] using finiteCorr_truncate Γ W ω i j t n

/-- Infinite-volume limit of the two-point function, without averaging
the disorder. -/
theorem finiteCorr_tendsto (W : ℝ) (ω : ℤ → ℝ) (i j : ℤ) (t : ℝ) :
    Tendsto (fun Λ => finiteCorr Λ W ω i j t) atTop (𝓝 (lineCorr W ω i j t)) :=
  (finiteCorr_local W ω i j).tendsto t

theorem finiteCorr_error (W : ℝ) (ω : ℤ → ℝ) (i j : ℤ) (t : ℝ) (n : ℕ)
    {Γ : Finset ℤ} (hΓ : Icc (j-n) (j+n) ⊆ Γ) :
    |finiteCorr Γ W ω i j t - lineCorr W ω i j t| ≤
      4 * Real.exp (8 * |t|) * (1/2 : ℝ)^n := by
  have h := (finiteCorr_local W ω i j).error n Γ hΓ t
  norm_num at h
  exact h

theorem lineCorr_continuous (W : ℝ) (ω : ℤ → ℝ) (i j : ℤ) :
    Continuous (lineCorr W ω i j) :=
  (finiteCorr_local W ω i j).continuous (by norm_num) fun Γ =>
    finiteCorr_continuous Γ W ω i j

theorem lineCorr_decay (W : ℝ) (ω : ℤ → ℝ) (i j : ℤ) (t : ℝ) :
    |lineCorr W ω i j t| ≤ 4 * Real.exp (8 * |t|) * (1/2 : ℝ)^(i-j).natAbs :=
  le_of_tendsto' (finiteCorr_tendsto W ω i j t).abs fun Γ => finiteCorr_decay Γ W ω i j t

theorem lineCorr_le_one (W : ℝ) (ω : ℤ → ℝ) (i j : ℤ) (t : ℝ) :
    |lineCorr W ω i j t| ≤ 1 :=
  le_of_tendsto' (finiteCorr_tendsto W ω i j t).abs fun Γ => finiteCorr_le_one Γ W ω i j t

end Mbl.Heisenberg
