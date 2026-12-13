module

public import Mbl.Localization.Entanglement.ExteriorMean
public import Mbl.Localization.Entanglement.Embedding
public import Mbl.Localization.Entanglement.Interior
public import Mbl.Localization.Entanglement.ChoiTime

/-!
# Finite-time entanglement across a cut with arbitrary exteriors

The conditional evolutions on the interior can have different energy
corrections for every pair of exterior states. Each must resolve its
own energy differences. The estimates make no separation assumption
between different exterior configurations.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Entanglement

open Matrix Finset Mbl.Memory Mbl.LateTime
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate


variable {A D : Type*} [Fintype A] [Fintype D] [DecidableEq D] [Nonempty D]
    {T ε K δ : ℝ}

omit [Nonempty D] in
/-- Exponential of minus twice the min-entropy of a pure state. -/
lemma exp_minEntropy {Y : Matrix A D ℂ} (hy : frobSq Y = 1) :
    Real.exp (-2 * minEntropy Y) = ‖Y‖^4 := by
  rw [minEntropy, neg_mul_neg, two_mul, Real.exp_add, Real.exp_log (op_sq_pos hy)]
  ring

omit [Nonempty D] in
/-- A moment estimate translates to the actual fraction of times
of low min-entropy in the finite interval. -/
theorem fraction_minEntropy {Y : ℝ → Matrix A D ℂ} (hy : Continuous Y)
    (hu : ∀ t, frobSq (Y t) = 1) (hT : 0 < T) (s : ℝ) :
    timeFraction {t | minEntropy (Y t) < s} T ≤
      Real.exp (2*s) * mean (fun t => ‖Y t‖^4) T := by
  rw [← Exterior.mean_scale]
  refine fraction_markov (continuous_const.mul (hy.norm.pow _)) (fun t => ?_) ?_ hT
  · change 0 ≤ Real.exp (2*s) * ‖Y t‖^4
    positivity
  · intro t ht
    change minEntropy (Y t) < s at ht
    change 1 ≤ Real.exp (2*s) * ‖Y t‖^4
    rw [← exp_minEntropy (hu t), ← Real.exp_add, Real.one_le_exp_iff]
    linarith

namespace Exterior

variable {B C L R : Type*} [Fintype B] [Fintype C] [Fintype L] [Fintype R]
    [DecidableEq B] [DecidableEq C] [DecidableEq L] [DecidableEq R]
    {V : Matrix A (B × L) ℂ} {W : Matrix D (C × R) ℂ}
    {w : B → C → ℂ} {F : B → C → ℝ → Matrix L R ℂ}
    {Y : ℝ → Matrix A D ℂ}

/-- Any isometric realization and any vector perturbation in the larger
Hilbert space are allowed. In particular the proof is independent of
the dimensions of the two exterior systems and any passive copies. -/
theorem perturbed_fourth (hw : ∑ b, ∑ c, ‖w b c‖^2 ≤ 1)
    (hf : ∀ b c, Continuous (F b c))
    (hm : ∀ b c, mean (fun t => ‖F b c t‖^4) T ≤ K) (hk : 0 ≤ K)
    (hv : Vᴴ * V = 1) (hw' : Wᴴ * W = 1) (hy : Continuous Y)
    (hT : 0 < T) (he : 0 ≤ ε)
    (herr : ∀ t ∈ Set.Icc 0 T,
      frobSq (Y t - embed V W (weighted w (fun b c => F b c t))) ≤ ε^2) :
    mean (fun t => ‖Y t‖^4) T ≤ 8 * (K + ε^4) := by
  apply fourth_mean hw hf hm hk hy.norm (fun _ => norm_nonneg _) hT
  intro t ht
  have hh := (abs_le.mp (norm_distance hv hw' _ _ he (herr t ht))).2
  exact (sub_le_iff_le_add'.mp hh)

variable {I : Type*} [Fintype I] [Nonempty R] {X : B → C → I → Matrix L R ℂ}
    {E : B → C → I → ℝ}

/-- Combine the interior purity bound with reassembly. Each pair of
exterior indices may have a different spectrum and a different basis. -/
theorem assembled_fourth (hw : ∑ b, ∑ c, ‖w b c‖^2 ≤ 1)
    (hgap : ∀ b c, PairGap (E b c) δ) (hδ : 0 < δ)
    (hpur : ∀ b c, frobSq (rightDensity (X b c)) + frobSq (leftDensity (X b c)) ≤ K)
    (hk : 0 ≤ K) (hv : Vᴴ * V = 1) (hw' : Wᴴ * W = 1) (hy : Continuous Y)
    (hT : 0 < T) (he : 0 ≤ ε)
    (herr : ∀ t ∈ Set.Icc 0 T, frobSq (Y t - embed V W
      (weighted w (fun b c => Moment.wave (X b c) (E b c) t))) ≤ ε^2) :
    mean (fun t => ‖Y t‖^4) T ≤ 8 * ((1 + 17 / (T*δ)) * K + ε^4) := by
  exact perturbed_fourth hw (fun b c => wave_continuous (X b c) (E b c))
    (fun b c => (finite_fourth _ (hgap b c) hδ hT).trans
      (mul_le_mul_of_nonneg_left (hpur b c) (by positivity))) (by positivity)
    hv hw' hy hT he herr

/-- Finite-window upper bound on low min-entropy times, uniform over
all exterior dimensions. -/
theorem front_fraction (hw : ∑ b, ∑ c, ‖w b c‖^2 ≤ 1)
    (hgap : ∀ b c, PairGap (E b c) δ) (hδ : 0 < δ)
    (hpur : ∀ b c, frobSq (rightDensity (X b c)) + frobSq (leftDensity (X b c)) ≤ K)
    (hk : 0 ≤ K) (hv : Vᴴ * V = 1) (hw' : Wᴴ * W = 1) (hy : Continuous Y)
    (hu : ∀ t, frobSq (Y t) = 1) (hT : 0 < T) (he : 0 ≤ ε)
    (herr : ∀ t ∈ Set.Icc 0 T, frobSq (Y t - embed V W
      (weighted w (fun b c => Moment.wave (X b c) (E b c) t))) ≤ ε^2) (s : ℝ) :
    timeFraction {t | minEntropy (Y t) < s} T ≤
      Real.exp (2*s) * (8 * ((1 + 17 / (T*δ)) * K + ε^4)) :=
  (fraction_minEntropy hy hu hT s).trans (mul_le_mul_of_nonneg_left
    (assembled_fourth hw hgap hδ hpur hk hv hw' hy hT he herr) (Real.exp_pos _).le)

end Exterior

end Mbl.Localization.Entanglement
