module

public import Mbl.Grain.EnergyBins
public import Mbl.Grain.Decay

/-!
# Inverting the commutator above a prescribed frequency

On a matrix with zero entries between levels closer than R, the
commutator with the Hamiltonian controls the operator norm with a
dimension-independent prefactor 33/(2R). Grouping levels into bins
avoids analytic assumptions on a Fourier multiplier.
-/

@[expose] public section

noncomputable section

namespace Mbl.Grain

open Matrix Mbl.Memory
open scoped Matrix.Norms.L2Operator

lemma bin_gap {x y : ℝ} (h : 33 ≤ |x-y|) :
    33 ≤ ⌊x⌋ - ⌊y⌋ ∨ 33 ≤ ⌊y⌋ - ⌊x⌋ := by
  have hx := Int.floor_le x
  have hy := Int.floor_le y
  have gx := Int.lt_floor_add_one x
  have gy := Int.lt_floor_add_one y
  rcases le_abs.mp h with h|h
  · left
    have hs : (32:ℝ) < (⌊x⌋:ℝ) - ⌊y⌋ := by linarith
    have hb : (32:ℤ) < ⌊x⌋ - ⌊y⌋ := by exact_mod_cast hs
    omega
  · right
    have hs : (32:ℝ) < (⌊y⌋:ℝ) - ⌊x⌋ := by linarith
    have hb : (32:ℤ) < ⌊y⌋ - ⌊x⌋ := by exact_mod_cast hs
    omega

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Y H U X Q : Matrix ι ι ℂ} {E : ι → ℝ} {R : ℝ}

theorem rounding_error (f : ι → ℝ) :
    ‖realDiag (fun i => (⌊f i⌋:ℝ)) - realDiag f‖ ≤ 1 := by
  unfold realDiag
  rw [diagonal_sub, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (f i)], by linarith [Int.floor_le (f i)]⟩

theorem commutator_round (A B C D Y : Matrix ι ι ℂ) (h : ‖A-B‖ ≤ 1) (k : ‖C-D‖ ≤ 1) :
    ‖A * Y - Y * C‖ ≤ ‖B * Y - Y * D‖ + 2 * ‖Y‖ := by
  have he : A * Y - Y * C = (B*Y - Y*D) + ((A-B)*Y - Y*(C-D)) := by
    rw [sub_mul, mul_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sub_le _ _).trans ?_))
  rw [two_mul]
  exact add_le_add ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h))
    ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) k))

theorem unit_filter (f g : ι → ℝ) (Y : Matrix ι ι ℂ)
    (h : ∀ i j, Y i j ≠ 0 → 33 ≤ |f i - g j|) :
    2 * ‖Y‖ ≤ ‖realDiag f * Y - Y * realDiag g‖ := by
  have hi := integer_filter (fun i => ⌊f i⌋) (fun j => ⌊g j⌋) Y (fun i j h₀ => bin_gap (h i j h₀))
  have hr := commutator_round _ _ _ _ Y (rounding_error f) (rounding_error g)
  linarith

theorem two_diagonal_filter {F : ι → ℝ} (hR : 0 < R)
    (h : ∀ i j, Y i j ≠ 0 → R ≤ |E i - F j|) :
    2 * ‖Y‖ ≤ 33 / R * ‖realDiag E * Y - Y * realDiag F‖ := by
  let a : ℝ := 33/R
  have ha : 0 < a := by unfold a; positivity
  have he (f : ι → ℝ) : realDiag (fun i => a * f i) = (a:ℂ) • realDiag f := by
    ext i j
    by_cases h : i = j <;> simp [realDiag, h]
  have hh (i j) (hij : Y i j ≠ 0) : 33 ≤ |a * E i - a * F j| := by
    rw [← mul_sub, abs_mul, abs_of_pos ha]
    exact (show (33:ℝ) = a*R from (div_mul_cancel₀ _ hR.ne').symm).trans_le
      (mul_le_mul_of_nonneg_left (h i j hij) ha.le)
  have hb := unit_filter (fun i => a * E i) (fun j => a * F j) Y hh
  rw [he E, he F, smul_mul_assoc, mul_smul_comm, ← smul_sub, norm_smul,
    Complex.norm_real, Real.norm_of_nonneg ha.le] at hb
  exact hb

theorem diagonal_filter (hR : 0 < R)
    (h : ∀ i j, Y i j ≠ 0 → R ≤ |E i - E j|) :
    2 * ‖Y‖ ≤ 33 / R * ‖realDiag E * Y - Y * realDiag E‖ :=
  two_diagonal_filter hR h

/-- An operator between two energy bases. Neither spectrum is assumed
simple and the spectra can overlap. -/
theorem pair_filter {V K : Matrix ι ι ℂ} {F : ι → ℝ}
    (hU : U ∈ unitary (Matrix ι ι ℂ)) (hV : V ∈ unitary (Matrix ι ι ℂ))
    (hE : coords U H = realDiag E) (hF : coords V K = realDiag F)
    (hR : 0 < R) (h : ∀ i j, |E i - F j| < R → (star U * Y * V) i j = 0) :
    2 * ‖Y‖ ≤ 33/R * ‖H * Y - Y * K‖ := by
  have hn (A : Matrix ι ι ℂ) : ‖star U * A * V‖ = ‖A‖ := by
    rw [CStarRing.norm_mul_mem_unitary _ hV,
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hU)]
  have he : star U * (H * Y - Y * K) * V =
      realDiag E * (star U * Y * V) - (star U * Y * V) * realDiag F := by
    rw [← hE, ← hF, coords, coords, mul_sub, sub_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U, (Unitary.mem_iff.mp hU).2, one_mul,
      ← Matrix.mul_assoc V, (Unitary.mem_iff.mp hV).2, one_mul]
  rw [← hn Y, ← hn (H * Y - Y * K), he]
  exact two_diagonal_filter hR fun i j hne => le_of_not_gt fun hl => hne (h i j hl)

/-- Arbitrary energy multiplicities are allowed. Only the matrix
elements of the specified operator need a lower frequency cutoff. -/
theorem high_frequency (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (hR : 0 < R) (h : ∀ i j, |E i - E j| < R → coords U Y i j = 0) :
    2 * ‖Y‖ ≤ 33 / R * ‖H * Y - Y * H‖ := by
  rw [← coords_norm hU Y, ← coords_norm hU (H * Y - Y * H), coords_sub, coords_mul hU,
    coords_mul hU, hE]
  exact diagonal_filter hR fun i j hne => le_of_not_gt fun hl => hne (h i j hl)

/-- Low-frequency transitions preserve the range of Q. It suffices to
test this on each individual spectral pair. -/
theorem leakage_filter (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (hq : Commute H Q) (hR : 0 < R)
    (h : ∀ i j, |E i - E j| < R → coords U ((1-Q) * X * Q) i j = 0) :
    2 * leakage Q X ≤ 33/R * leakage Q (H * X - X * H) := by
  have hb := high_frequency hU hE hR h
  have hs : H * (1-Q) = (1-Q)*H := by rw [mul_sub, sub_mul, mul_one, one_mul, hq.eq]
  rw [← mul_assoc H, ← mul_assoc H, hs, mul_assoc _ Q H, ← hq.eq, mul_assoc (1-Q) H] at hb
  simpa only [leakage, mul_sub, sub_mul, mul_assoc] using hb

end Mbl.Grain
