import Kpz.ThermalCurrent.Renewal

/-!
# Absolute convergence of the spin response

The loss on singletons controls the sum of the lengths of the images
of each vector. Applied before summing the renewal equation, this gives
an absolute bound on the individual coefficients, uniformly in the
dimension of the auxiliary spin.
-/

noncomputable section

open Finset HasAntidiagonal

namespace Kpz.ThermalCurrent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {P : H →ₗ[ℂ] H} {w D : ℝ}

namespace Renewal

variable (R : Renewal P w D)

theorem columns (hw : 0 < w) (hd : 0 < D) (x : H) (s : Finset ℕ) :
    ‖x‖ + D * w * ∑ n ∈ s, R.p n * ‖R.E n x‖ ≤ D * w * ‖x‖ := by
  let g (n : ℕ) := R.p n * ‖R.E n x‖
  have hg (n) : 0 ≤ g n := mul_nonneg (R.nonneg n) (norm_nonneg _)
  have hA (n) : 0 ≤ R.p n * R.A x n :=
    mul_nonneg (R.nonneg n) ((sq_nonneg _).trans (R.schwarz x n))
  by_cases hx : x = 0
  · have hz (n) : g n = 0 := by
      have h := sum_le_hasSum {n} (fun i _ => hA i) (R.stationary x)
      rw [sum_singleton, show ‖x‖ = 0 from by simp [hx], zero_pow (by decide : 2 ≠ 0)] at h
      rcases (mul_eq_zero.mp (le_antisymm h (hA n))) with h | h
      · simp [g, h]
      · have ht := R.schwarz x n
        rw [h] at ht
        have he : ‖R.E n x‖ = 0 := by nlinarith
        simp [g, he]
    change ‖x‖ + D * w * ∑ n ∈ s, g n ≤ _
    simp [hz, hx]
  let t := insert 1 s
  let f (n : ℕ) := R.p n * ‖x‖^2 + R.p n * R.A x n
  have hf : ∑ n ∈ t, f n ≤ 1 * ‖x‖^2 + ‖x‖^2 :=
    sum_le_hasSum t (fun n _ => add_nonneg (mul_nonneg (R.nonneg n) (sq_nonneg _)) (hA n))
      ((R.prob.mul_right (‖x‖^2)).add (R.stationary x))
  have he (n) : R.p n * (R.A x n - ‖R.E n x‖^2) ≤ f n - 2 * ‖x‖ * g n := by
    unfold f g
    linarith [mul_nonneg (R.nonneg n) (sq_nonneg (‖x‖ - ‖R.E n x‖))]
  have h1 := (he 1).trans (single_le_sum (f := fun n => f n - 2 * ‖x‖ * g n)
    (fun n _ => (mul_nonneg (R.nonneg n) (sub_nonneg.mpr (R.schwarz x n))).trans (he n))
    (show 1 ∈ t from mem_insert_self ..))
  rw [sum_sub_distrib, ← mul_sum] at h1
  have h2 := sum_le_sum_of_subset_of_nonneg (f := g) (subset_insert 1 s) (fun n _ _ => hg n)
  have h3 : R.p 1 * (R.A x 1 - ‖R.E 1 x‖^2) ≤ 2 * ‖x‖^2 - 2 * ‖x‖ * ∑ n ∈ s, g n := by
    linarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * ‖x‖ by positivity)]
  have h4 := (R.defect x).trans (mul_le_mul_of_nonneg_left h3 (show 0 ≤ D * w by positivity))
  change ‖x‖ + D * w * ∑ n ∈ s, g n ≤ _
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hx)
  linarith

theorem sum_columns (hw : 0 < w) (hd : 0 < D) (x : H) :
    Summable (fun n => R.p n * ‖R.E n x‖) ∧
      ∑' n, R.p n * ‖R.E n x‖ ≤ ‖x‖ := by
  have h (N : ℕ) : ∑ n ∈ range N, R.p n * ‖R.E n x‖ ≤ ‖x‖ := by
    apply le_of_mul_le_mul_left _ (mul_pos hd hw)
    exact (le_add_of_nonneg_left (norm_nonneg x)).trans (R.columns hw hd x _)
  have s := summable_of_sum_range_le (fun n => mul_nonneg (R.nonneg n) (norm_nonneg _)) h
  exact ⟨s, s.tsum_le_of_sum_range_le h⟩

/-- A renewal equation for vector coefficients. A Fourier phase, if
present, is already included both in the coefficients and in E. -/
def Solves (U Y : ℕ → H) : Prop :=
  ∀ n, Y n = U n + ∑ j ∈ range (n+1), (R.p (n-j):ℂ) • R.E (n-j) (Y j)

end Renewal

/-- The triangular truncation of a convolution is dominated by its
rectangular truncation for nonnegative entries. -/
theorem triangle_le_square (f : ℕ → ℕ → ℝ) (hf : ∀ i j, 0 ≤ f i j) (N : ℕ) :
    ∑ i ∈ range N, ∑ j ∈ range (i+1), f j (i-j) ≤
      ∑ j ∈ range N, ∑ l ∈ range N, f j l := by
  have hd : (↑(range N) : Set ℕ).PairwiseDisjoint HasAntidiagonal.antidiagonal := by
    intro n _ m _ hnm
    apply disjoint_left.mpr
    intro p hp hq
    exact hnm ((HasAntidiagonal.mem_antidiagonal.mp hp).symm.trans
      (HasAntidiagonal.mem_antidiagonal.mp hq))
  simp_rw [← Nat.sum_antidiagonal_eq_sum_range_succ f]
  rw [← sum_biUnion (f := fun p => f p.1 p.2) hd, ← sum_product']
  apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => hf p.1 p.2)
  intro p hp
  obtain ⟨n, hn, hp⟩ := mem_biUnion.mp hp
  have h := HasAntidiagonal.mem_antidiagonal.mp hp
  rw [mem_range] at hn
  rw [mem_product, mem_range, mem_range]
  omega

namespace Renewal

variable {R : Renewal P w D} {U Y : ℕ → H}

/-- The total outgoing norm up to any length is controlled by the
incoming norm up to that same length. No convergence is assumed. -/
theorem Solves.prefix (h : R.Solves U Y) (hw : 0 < w) (hd : 0 < D) (N : ℕ) :
    ∑ n ∈ range N, ‖Y n‖ ≤ D * w * ∑ n ∈ range N, ‖U n‖ := by
  let f (j l : ℕ) := R.p l * ‖R.E l (Y j)‖
  have h1 (n) : ‖Y n‖ ≤ ‖U n‖ + ∑ j ∈ range (n+1), f j (n-j) := by
    rw [h n]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le ..).trans ?_))
    apply sum_le_sum
    intro j _
    simp [f, norm_smul, Real.norm_eq_abs, abs_of_nonneg (R.nonneg _)]
  have h2 := sum_le_sum (s := range N) (fun i _ => h1 i)
  rw [sum_add_distrib] at h2
  have h3 := triangle_le_square f (fun j l => mul_nonneg (R.nonneg l) (norm_nonneg _)) N
  have h4 : (∑ j ∈ range N, ‖Y j‖) + D * w * (∑ j ∈ range N, ∑ l ∈ range N, f j l) ≤
      D * w * (∑ j ∈ range N, ‖Y j‖) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun j _ => R.columns hw hd _ _
  linarith [mul_le_mul_of_nonneg_left (h2.trans (add_le_add le_rfl h3)) (mul_pos hd hw).le]

theorem Solves.absolute (h : R.Solves U Y) (hw : 0 < w) (hd : 0 < D)
    (hu : Summable fun n => ‖U n‖) :
    Summable (fun n => ‖Y n‖) ∧ ∑' n, ‖Y n‖ ≤ D * w * ∑' n, ‖U n‖ := by
  have h1 (N) : ∑ n ∈ range N, ‖Y n‖ ≤ D * w * ∑' n, ‖U n‖ :=
    (h.prefix hw hd N).trans (mul_le_mul_of_nonneg_left
      (hu.sum_le_tsum _ (fun _ _ => norm_nonneg _)) (mul_pos hd hw).le)
  have s := summable_of_sum_range_le (fun n => norm_nonneg _) h1
  exact ⟨s, s.tsum_le_of_sum_range_le h1⟩

end Renewal

/-- Sum a double series along anti-diagonals. -/
theorem sum_diagonal {V : Type*} [NormedAddCommGroup V] {f : ℕ × ℕ → V}
    {v : V} (h : HasSum f v) :
    HasSum (fun n => ∑ j ∈ range (n+1), f (j,n-j)) v := by
  apply ((HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr h).sigma)
  intro n
  rw [← Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f (i,j)),
    ← sum_finset_coe]
  exact hasSum_fintype _

namespace Renewal

variable {R : Renewal P w D} {U Y : ℕ → H}

/-- The response on the whole closed disk can be computed by the
resolvent. Absolute convergence of the double series justifies
regrouping terms by their total length, including at the boundary. -/
theorem Solves.equation [FiniteDimensional ℂ H] (h : R.Solves U Y) (hw : 0 < w)
    (hd : 0 < D) (hu : Summable fun n => ‖U n‖) :
    (∑' j, Y j) - P (∑' j, Y j) = ∑' j, U j := by
  let f (p : ℕ × ℕ) := (R.p p.2 : ℂ) • R.E p.2 (Y p.1)
  have hy := (h.absolute hw hd hu).1
  have hnorm (i j : ℕ) : ‖f (i,j)‖ = R.p j * ‖R.E j (Y i)‖ := by
    simp [f, norm_smul, Real.norm_eq_abs, abs_of_nonneg (R.nonneg j)]
  have hf : Summable f := by
    apply Summable.of_norm
    apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    simp_rw [hnorm]
    exact ⟨fun i => (R.sum_columns hw hd _).1, Summable.of_nonneg_of_le
      (fun i => tsum_nonneg fun j => mul_nonneg (R.nonneg j) (norm_nonneg _))
      (fun i => (R.sum_columns hw hd _).2) hy⟩
  have hh : HasSum f (P (∑' j, Y j)) := by
    convert hf.hasSum using 1
    rw [hf.tsum_prod]
    have ht : HasSum (fun j => P (Y j)) (P (∑' j, Y j)) :=
      hy.of_norm.hasSum.mapL P.toContinuousLinearMap
    rw [← ht.tsum_eq]
    exact tsum_congr fun j => (R.average (Y j)).tsum_eq.symm
  have hl : HasSum Y ((∑' j, U j) + P (∑' j, Y j)) :=
    (hu.of_norm.hasSum.add (sum_diagonal hh)).congr_fun h
  exact sub_eq_iff_eq_add.mpr hl.tsum_eq

end Renewal

/-- Multiplication by the Fourier phases preserves all absolute
bounds. This also applies when the end blocks are only partially
swept. -/
theorem summable_phase {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {U : ℕ → V} {z : ℂ} (hz : ‖z‖ ≤ 1) (hu : Summable (fun n => ‖U n‖)) :
    Summable (fun n => ‖z^n • U n‖) ∧
      ∑' n, ‖z^n • U n‖ ≤ ∑' n, ‖U n‖ := by
  have h (n) : ‖z^n • U n‖ ≤ ‖U n‖ := by
    rw [norm_smul,norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
  have s := Summable.of_nonneg_of_le (fun n => norm_nonneg _) h hu
  exact ⟨s, s.tsum_le_tsum h hu⟩

end Kpz.ThermalCurrent
