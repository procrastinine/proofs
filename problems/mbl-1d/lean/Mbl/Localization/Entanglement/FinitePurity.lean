module

public import Mbl.Localization.Entanglement.ReductionWave
public import Mbl.LateTime.Dephasing

/-!
# Finite-time dephasing of a bipartite state

A positive time average of the purity admits a relative estimate.
Combining all diagonal transitions into one frequency removes any
factor depending on the size of the system from the error.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Entanglement

open Matrix Finset Mbl.Memory Mbl.LateTime
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate


open Transition

variable {I L R : Type*} [Fintype I] [Fintype L] [Fintype R]
    {E : I → ℝ} {δ T : ℝ}

lemma mean_mono_real {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hT : 0 < T) (h : ∀ t ∈ Set.Icc 0 T, f t ≤ g t) : mean f T ≤ mean g T := by
  rw [mean, mean, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hT.le
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) h) (by positivity)

omit [Fintype L] [Fintype R] in
lemma wave_continuous (X : I → Matrix L R ℂ) (E : I → ℝ) :
    Continuous (Moment.wave X E) :=
  continuous_finsetSum _ fun _ _ => (continuous_phase _).smul continuous_const

lemma purity_continuous (X : I → Matrix L R ℂ) (E : I → ℝ) :
    Continuous (fun t => purity (Moment.wave X E t)) := by
  simp_rw [← signal_re]
  exact Complex.continuous_re.comp (continuous_pairs (signal_expansion X E))

/-- The estimate is relative to the exact constant Fourier coefficient.
It does not require the input state to be normalized, or the individual
coefficient matrices to be orthogonal. -/
theorem finite_purity_exact (X : I → Matrix L R ℂ) (h : PairGap E δ)
    (hδ : 0 < δ) (hT : 0 < T) :
    mean (fun t => purity (Moment.wave X E t)) T ≤
      (1 + 17 / (T*δ)) * (frobSq (rightDensity X) + frobSq (leftDensity X) -
        ∑ i, purity (X i)) := by
  have ht := dephasing_upper (e := energy E) (c := gram X)
    (d := fun a => frobSq (coefficient X a)) (F := signal X E) hδ hT
    (fun a b hab => separated h a b (fun he => hab (congrArg _ he))) (multiplicity h hδ)
    (fun _ => frobSq_nonneg _) (fun a b _ => gram_bound X a b) (signal_expansion X E)
    (fun t => by rw [signal_re]; exact purity_nonneg _) (diagonal_sum X h hδ).le
  rw [← Complex.reCLM_apply, ← mean_map (continuous_pairs (signal_expansion X E)) Complex.reCLM T,
    eq_sub_of_add_eq (weight_identity X)] at ht
  norm_num only [Complex.reCLM_apply, signal_re, Nat.cast_one, mul_one, show (1:ℝ)+16 = 17 by
    norm_num] at ht
  exact ht

/-- Dimension-free finite-time purity in terms of the two diagonal ensembles. -/
theorem finite_purity (X : I → Matrix L R ℂ) (h : PairGap E δ)
    (hδ : 0 < δ) (hT : 0 < T) :
    mean (fun t => purity (Moment.wave X E t)) T ≤
      (1 + 17 / (T*δ)) * (frobSq (rightDensity X) + frobSq (leftDensity X)) :=
  (finite_purity_exact X h hδ hT).trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (sum_nonneg (fun _ _ => purity_nonneg _))) (by positivity))

/-- Fourth moment of the largest Schmidt coefficient over a finite time window. -/
theorem finite_fourth [DecidableEq R] [Nonempty R] (X : I → Matrix L R ℂ) (h : PairGap E δ)
    (hδ : 0 < δ) (hT : 0 < T) :
    mean (fun t => ‖Moment.wave X E t‖^4) T ≤
      (1 + 17 / (T*δ)) * (frobSq (rightDensity X) + frobSq (leftDensity X)) :=
  (mean_mono_real ((wave_continuous X E).norm.pow _) (purity_continuous X E) hT
    (fun _ _ => op_fourth_le_purity _)).trans (finite_purity X h hδ hT)

end Mbl.Localization.Entanglement
