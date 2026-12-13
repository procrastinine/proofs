module

public import Kpz.Profile.WaveUniformPoisson

/-!
# Leading minors and the derivative spectrum

The top logarithms of singular values are a nonnegative boundary
majorant for the logarithm of each leading minor. Their integrals
bound the corresponding sums in the derivative spectrum. For the
whole determinant both sums vanish.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory

namespace Kpz.Profile.UniformColour.Certificate.Angular

variable {n : ℕ} {R : ℝ} {f : ℕ → ℝ} {g : ℝ → ℕ → ℝ}

/-- The bound at each exterior rank, with equality for the determinant. -/
structure RankMajorant (n : ℕ) (R : ℝ) (f : ℕ → ℝ) (g : ℝ → ℕ → ℝ) : Prop where
  ordered : AntitoneOn f (Iio n)
  partial_sum : ∀ k ≤ n, ∑ i ∈ Finset.range k, f i ≤
    ∑ i ∈ Finset.range k, 2/(π*R) * ∫ θ in (0:ℝ)..π, g θ i * sin θ
  total : ∑ i ∈ Finset.range n, f i =
    ∑ i ∈ Finset.range n, 2/(π*R) * ∫ θ in (0:ℝ)..π, g θ i * sin θ

lemma positive_prefix (hs : AntitoneOn f (Iio n))
    (ht : ∑ i ∈ Finset.range n, f i = 0) {k : ℕ} (hk : k ≤ n) :
    0 ≤ ∑ i ∈ Finset.range k, f i := by
  rcases hk.eq_or_lt with rfl|hlt
  · exact ht.ge
  rcases le_total (f k) 0 with h|h
  · have he := Finset.sum_range_add_sum_Ico f hk
    rw [ht] at he
    have hi : ∑ i ∈ Finset.Ico k n, f i ≤ 0 := by
      apply Finset.sum_nonpos
      intro i hi
      obtain ⟨hki,hin⟩ := Finset.mem_Ico.mp hi
      exact (hs (mem_Iio.mpr hlt) (mem_Iio.mpr hin) hki).trans h
    linarith only [he,hi]
  exact Finset.sum_nonneg fun i hi => h.trans (hs
    (mem_Iio.mpr ((Finset.mem_range.mp hi).trans hlt)) (mem_Iio.mpr hlt)
      (Finset.mem_range.mp hi).le)

/-- Eigenvalues of the derivative divided by i, logarithms of the
singular values, and scalar minors in the derivative eigenbasis.
The disk has been rescaled to unit radius in the argument of F. -/
structure RankData (n : ℕ) (R : ℝ) (f : ℕ → ℝ) (g : ℝ → ℕ → ℝ) : Prop where
  ordered : AntitoneOn f (Iio n)
  sorted : ∀ θ ∈ Icc (0:ℝ) π, AntitoneOn (g θ) (Iio n)
  trace : ∑ i ∈ Finset.range n, f i = 0
  determinant : ∀ θ ∈ Icc (0:ℝ) π, ∑ i ∈ Finset.range n, g θ i = 0
  arcs : ∀ i < n, ContinuousOn (fun θ => g θ i) (Icc (0:ℝ) π)
  minors : ∀ k < n, ∃ F : ℂ → ℂ, Arc.Minor F (R * ∑ i ∈ Finset.range k, f i) ∧
    ∀ θ ∈ Icc (0:ℝ) π, ‖F (Arc.arc θ)‖ ≤ exp (∑ i ∈ Finset.range k, g θ i)

lemma RankData.integrable (h : RankData n R f g) (i : ℕ) (hi : i < n) :
    IntervalIntegrable (fun θ => g θ i * sin θ) volume 0 π := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le pi_pos.le]
  exact (h.arcs _ hi).mul continuous_sin.continuousOn

lemma RankData.integral (h : RankData n R f g) {k : ℕ} (hk : k ≤ n) :
    (∑ i ∈ Finset.range k, 2/(π*R) * ∫ θ in (0:ℝ)..π, g θ i * sin θ) =
      2/(π*R) * ∫ θ in (0:ℝ)..π, (∑ i ∈ Finset.range k, g θ i)*sin θ := by
  simp only [Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum
    (f := fun i θ => g θ i * sin θ) (fun i hi => h.integrable i
      ((Finset.mem_range.mp hi).trans_le hk)),Finset.mul_sum]

lemma RankData.total (h : RankData n R f g) :
    (∑ i ∈ Finset.range n, f i) =
      ∑ i ∈ Finset.range n, 2/(π*R) * ∫ θ in (0:ℝ)..π, g θ i * sin θ := by
  rw [h.trace,h.integral le_rfl]
  have he : (∫ θ in (0:ℝ)..π, (∑ i ∈ Finset.range n, g θ i)*sin θ) = 0 := by
    convert intervalIntegral.integral_congr (a := (0:ℝ)) (b := π) (μ := volume)
      (f := fun θ => (∑ i ∈ Finset.range n, g θ i)*sin θ) (g := fun _ => (0:ℝ)) ?_ using 1
    · simp
    rw [uIcc_of_le pi_pos.le]
    exact fun θ ht => by dsimp only; rw [h.determinant _ ht,zero_mul]
  rw [he,mul_zero]

theorem RankData.majorant (h : RankData n R f g) (hr : 0 < R) : RankMajorant n R f g := by
  refine ⟨h.ordered,?_,h.total⟩
  intro k hk
  rcases hk.eq_or_lt with rfl|hlt
  · exact h.total.le
  rw [h.integral hk,← div_div,div_mul_eq_mul_div,le_div_iff₀ hr,mul_comm _ R]
  obtain ⟨F,hF,hb⟩ := h.minors k hlt
  exact hF.poisson (L := fun θ => ∑ i ∈ Finset.range k, g θ i)
    (continuousOn_finsetSum _ (fun i hi => h.arcs i ((Finset.mem_range.mp hi).trans hlt)))
    (fun θ ht => positive_prefix (h.sorted _ ht) (h.determinant _ ht) hk) hb

end Kpz.Profile.UniformColour.Certificate.Angular
