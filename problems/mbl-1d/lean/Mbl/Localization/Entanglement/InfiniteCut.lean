module

public import Mbl.Localization.Entanglement.InfiniteFraction
public import Mbl.Localization.Entanglement.Approximation

/-!
# Existence of the min-entropy on the line

Finite-volume vectors can be compared after independent isometric
inclusions on the two sides of the cut. Cauchy convergence in vector
norm alone suffices for min-entropy. One fixed approximation of finite
rank prevents the largest Schmidt coefficient from tending to zero.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Entanglement

open Filter MeasureTheory Matrix Finset Mbl.Memory Mbl.LateTime
open scoped Topology Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate


variable {J : Type*} [SemilatticeSup J] [Nonempty J]
    {A D : J → Type*} [∀ j, Fintype (A j)] [∀ j, Fintype (D j)]
    [∀ j, DecidableEq (A j)] [∀ j, DecidableEq (D j)]
    [∀ j, Nonempty (D j)] {X : ∀ j, Matrix (A j) (D j) ℂ}

/-- A sufficiently large finite volume approximates all subsequent
ones in vector norm, up to independent isometries on the two sides.
These isometries can depend on the two volumes. -/
def CutCauchy (X : ∀ j, Matrix (A j) (D j) ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ i, ∀ j ≥ i,
    ∃ V : Matrix (A j) (A i) ℂ, ∃ W : Matrix (D j) (D i) ℂ,
      Vᴴ * V = 1 ∧ Wᴴ * W = 1 ∧ frobSq (X j - embed V W (X i)) ≤ ε^2

/-- Limiting largest Schmidt coefficient. -/
def largestLimit (X : ∀ j, Matrix (A j) (D j) ℂ) : ℝ :=
  limUnder atTop (fun j => ‖X j‖)

/-- Min-entropy obtained by exhaustion of the two sides. -/
def limitEntropy (X : ∀ j, Matrix (A j) (D j) ℂ) : ℝ :=
  -Real.log (largestLimit X ^ 2)

omit [∀ j, Nonempty (D j)] [Nonempty J] in
lemma CutCauchy.rank_bound (h : CutCauchy X) (hu : ∀ j, frobSq (X j) = 1) :
    ∃ i, ∀ j ≥ i, 3/4 ≤ (Fintype.card (D i):ℝ) * ‖X j‖^2 := by
  obtain ⟨i,hi⟩ := h (1/2) (by norm_num)
  refine ⟨i, ?_⟩
  intro j hj
  obtain ⟨V,W,_,_,herr⟩ := hi j hj
  have hr : (embed V W (X i)).rank ≤ Fintype.card (D i) :=
    (rank_mul_le _ _).trans (min_le_of_left_le (rank_le_card_width _))
  have hh := (rank_error (embed V W (X i)) (X j)).trans
    (add_le_add herr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) (sq_nonneg _)))
  rw [hu] at hh
  linarith

theorem CutCauchy.tendsto_norm (h : CutCauchy X) :
    Tendsto (fun j => ‖X j‖) atTop (𝓝 (largestLimit X)) := by
  have hc : CauchySeq (fun j => ‖X j‖) := by
    refine Metric.cauchySeq_iff'.2 fun ε he => ?_
    obtain ⟨i,hi⟩ := h (ε/2) (by positivity)
    refine ⟨i,fun j hj => ?_⟩
    obtain ⟨V,W,hv,hw,herr⟩ := hi j hj
    rw [Real.dist_eq]
    exact (norm_distance hv hw _ _ (by positivity) herr).trans_lt (half_lt_self he)
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete hc
  rw [largestLimit, hu.limUnder_eq]
  exact hu

theorem CutCauchy.limit_positive (h : CutCauchy X) (hu : ∀ j, frobSq (X j) = 1) :
    0 < largestLimit X ^ 2 := by
  obtain ⟨i,hi⟩ := h.rank_bound hu
  have hl : 3/4 ≤ (Fintype.card (D i) : ℝ) * largestLimit X ^ 2 :=
    ge_of_tendsto (tendsto_const_nhds.mul (h.tendsto_norm.pow 2))
      (eventually_atTop.mpr ⟨i,hi⟩)
  exact pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hl) (Nat.cast_nonneg _)

/-- The entropy limit is finite even if there is no bound on the sum
of Schmidt coefficients. -/
theorem CutCauchy.tendsto_entropy (h : CutCauchy X) (hu : ∀ j, frobSq (X j) = 1) :
    Tendsto (fun j => minEntropy (X j)) atTop (𝓝 (limitEntropy X)) :=
  ((h.tendsto_norm.pow 2).log (h.limit_positive hu).ne').neg

/-- The quantitative lower bound survives the thermodynamic limit
without a common exceptional time set in the finite volumes. -/
theorem limit_fraction [(atTop : Filter J).IsCountablyGenerated]
    {Y : ∀ j, ℝ → Matrix (A j) (D j) ℂ} {T K : ℝ}
    (hT : 0 < T) (hy : ∀ j, Continuous (Y j))
    (hu : ∀ j t, frobSq (Y j t) = 1)
    (hc : ∀ t, CutCauchy (fun j => Y j t))
    (hb : ∀ᶠ j in atTop, mean (fun t => ‖Y j t‖^4) T ≤ K)
    (s : ℝ) :
    timeFraction {t | limitEntropy (fun j => Y j t) < s} T ≤ Real.exp (2*s)*K :=
  infinite_fraction hT hy hu hb
    (fun t => (hc t).tendsto_entropy (fun j => hu j t)) s

end Mbl.Localization.Entanglement
