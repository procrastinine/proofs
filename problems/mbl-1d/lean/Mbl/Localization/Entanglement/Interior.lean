module

public import Mbl.Localization.Entanglement.FinitePurity
public import Mbl.Localization.Entanglement.Effective

/-!
# Conditional interior evolution and its two kinds of initial state

A scalar energy shift and individual level corrections are allowed.
The purity bounds for a vector and for a vectorized unitary then apply
to each exterior configuration separately.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Entanglement

open Matrix Finset Mbl.Memory Mbl.LateTime
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate


open Mbl.Probability.Packet

variable {I L R : Type*} [Fintype I] [Fintype L] [Fintype R] [DecidableEq I]
    [DecidableEq L] [DecidableEq R]

/-- Reshape a vector in a product basis into its matrix of coefficients. -/
def reshape (x : L × R → ℂ) : Matrix L R ℂ := Matrix.of fun i j => x (i,j)

omit [DecidableEq L] [DecidableEq R] in
lemma reshape_norm (x : L × R → ℂ) : frobSq (reshape x) = size x ^ 2 := by
  simp only [frobSq, reshape, of_apply, size_sq, Fintype.sum_prod_type]

/-- Evolution in a chosen orthonormal basis with prescribed levels. -/
def basisEvolution (U : Matrix I I ℂ) (E : I → ℝ) (t : ℝ) :=
  U * diagonal (fun a => phase (-(E a)) t) * Uᴴ

lemma basisEvolution_eq {H U : Matrix I I ℂ} {E : I → ℝ}
    (hu : U ∈ unitary (Matrix I I ℂ)) (he : coords U H = realDiag E) (t : ℝ) :
    basisEvolution U E t = propagator H (-t) := by
  simpa only [basisEvolution, reindex_refl_refl, Equiv.refl_symm, Equiv.refl_apply] using
    (spectral_cut (Equiv.refl I) hu he t).symm

lemma basisEvolution_choi (U : Matrix (L × R) (L × R) ℂ) (E : L × R → ℝ) (t : ℝ) :
    choi (basisEvolution U E t) = Moment.wave (slice U) E t := by
  rw [basisEvolution, choi_expansion]
  rfl

omit [DecidableEq L] [DecidableEq R] in
lemma components_sum (U : Matrix (L × R) (L × R) ℂ) (z : L × R → ℂ) :
    reshape (U *ᵥ z) = ∑ a, components U z a := by
  ext i j
  simp only [reshape, of_apply, Matrix.mulVec, dotProduct, Matrix.sum_apply,
    components, Matrix.smul_apply, column, smul_eq_mul, mul_comm]

lemma basisEvolution_state (U : Matrix (L × R) (L × R) ℂ)
    (E : L × R → ℝ) (x : L × R → ℂ) (t : ℝ) :
    reshape (basisEvolution U E t *ᵥ x) =
      Moment.wave (components U (Uᴴ *ᵥ x)) E t := by
  rw [basisEvolution, ← mulVec_mulVec, ← mulVec_mulVec, components_sum]
  exact sum_congr rfl fun i _ => by rw [components, mulVec_diagonal, components, smul_smul]

lemma components_orthogonal {U : Matrix (L × R) (L × R) ℂ}
    (hu : U ∈ unitary (Matrix (L × R) (L × R) ℂ)) (z : L × R → ℂ) :
    Moment.Orthogonal (components U z) (fun i => ‖z i‖^2) := by
  intro y
  have he : ∑ i, y i • components U z i = reshape (U *ᵥ (y * z)) := by
    rw [components_sum]
    exact sum_congr rfl fun i _ => by simp [components, smul_smul]
  rw [he, reshape_norm, size_unitary hu, size_sq]
  simp only [Pi.mul_apply, norm_mul, mul_pow]

variable {U : Matrix (L × R) (L × R) ℂ} {E : L × R → ℝ} {δ T : ℝ}

/-- A finite-time fourth moment for the quench from any input vector. -/
theorem state_fourth [Nonempty R] (hu : U ∈ unitary (Matrix (L × R) (L × R) ℂ))
    (x : L × R → ℂ) (h : PairGap E δ) (hδ : 0 < δ) (hT : 0 < T) :
    mean (fun t => ‖reshape (basisEvolution U E t *ᵥ x)‖^4) T ≤
      (1 + 17 / (T*δ)) * (((Fintype.card L : ℝ) + Fintype.card R) *
        collision (Uᴴ *ᵥ x)) := by
  simp_rw [basisEvolution_state]
  exact (finite_fourth _ h hδ hT).trans (mul_le_mul_of_nonneg_left
    (effective_dimension hu _) (by positivity))

/-- A finite-time fourth moment for the Choi vector of the interior dynamics. -/
theorem choi_fourth [Nonempty L] [Nonempty R]
    (hu : U ∈ unitary (Matrix (L × R) (L × R) ℂ))
    (h : PairGap E δ) (hδ : 0 < δ) (hT : 0 < T) :
    mean (fun t => ‖choi (basisEvolution U E t)‖^4) T ≤
      (1 + 17 / (T*δ)) * ((Fintype.card L:ℝ)⁻¹ + (Fintype.card R:ℝ)⁻¹) := by
  simp_rw [basisEvolution_choi]
  exact (finite_fourth _ h hδ hT).trans (mul_le_mul_of_nonneg_left
    (choi_purities hu) (by positivity))

omit [Fintype I] [DecidableEq I] in
/-- A scalar exterior energy and a small shift on each level are allowed.
The levels need only be resolved before the shifts are applied. -/
lemma resolved_correction {E : I → ℝ} (h : PairGap E δ)
    {e : I → ℝ} (he : ∀ i, |e i| ≤ δ/8) (b : ℝ) :
    PairGap (fun i => E i + b + e i) (δ/2) :=
  (h.corrected he b).mono (by linarith)

end Mbl.Localization.Entanglement
