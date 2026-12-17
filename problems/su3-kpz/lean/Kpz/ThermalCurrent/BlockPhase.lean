import Kpz.ThermalCurrent.BlockSeries

/-!
# Renewal kernels throughout the closed unit disk

Including a power of z in each block preserves the singleton defect.
The same estimate for the reciprocal of one minus the transition
therefore holds up to and including the unit circle.
-/

noncomputable section

open Finset

namespace Kpz.ThermalCurrent.Renewal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {P : H →ₗ[ℂ] H} {w D : ℝ} {z : ℂ} (R : Renewal P w D)
  (hw : 0 < w) (hd : 0 < D) (hz : ‖z‖ ≤ 1) (he : ∀ n, IsLinearMap ℂ (R.E n))

include hz in
theorem phase_norm (n : ℕ) (x : H) : ‖z^n • x‖ ≤ ‖x‖ := by
  rw [norm_smul, norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

variable [FiniteDimensional ℂ H]

include hw hd hz in
theorem phase_series (x : H) :
    Summable (fun n => (R.p n:ℂ) • z^n • R.E n x) := by
  apply Summable.of_norm_bounded (R.sum_columns hw hd x).1
  intro n
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (R.nonneg n)]
  exact mul_le_mul_of_nonneg_left (phase_norm hz _ _) (R.nonneg n)

/-- P(z) on the full adjoint space. -/
def transition (hw : 0 < w) (hd : 0 < D) (hz : ‖z‖ ≤ 1)
    (he : ∀ n, IsLinearMap ℂ (R.E n)) : H →ₗ[ℂ] H where
  toFun x := ∑' n, (R.p n:ℂ) • z^n • R.E n x
  map_add' x y := by
    rw [← (R.phase_series hw hd hz x).tsum_add (R.phase_series hw hd hz y)]
    apply tsum_congr
    intro n
    rw [(he n).map_add, smul_add, smul_add]
  map_smul' c x := by
    rw [RingHom.id_apply, ← ((R.phase_series hw hd hz x).hasSum.const_smul c).tsum_eq]
    apply tsum_congr
    intro n
    rw [(he n).map_smul, smul_comm (z^n) c, smul_comm (R.p n : ℂ) c]

/-- The real loss bound is insensitive to rotation of the block maps. -/
def phase (hw : 0 < w) (hd : 0 < D) (hz : ‖z‖ ≤ 1)
    (he : ∀ n, IsLinearMap ℂ (R.E n)) : Renewal (R.transition hw hd hz he) w D where
  p := R.p
  E n x := z^n • R.E n x
  A := R.A
  nonneg := R.nonneg
  prob := R.prob
  average x := (R.phase_series hw hd hz x).hasSum
  stationary := R.stationary
  schwarz x n := le_trans (pow_le_pow_left₀ (norm_nonneg _) (phase_norm hz _ _) 2)
    (R.schwarz x n)
  defect x := by
    refine (R.defect x).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) (R.nonneg _)) (mul_pos hd hw).le)
    exact pow_le_pow_left₀ (norm_nonneg _) (phase_norm hz _ _) 2

variable {R} {U Y : ℕ → H}

theorem Solves.power (h : R.Solves U Y) (hw : 0 < w) (hd : 0 < D) (hz : ‖z‖ ≤ 1)
    (he : ∀ n, IsLinearMap ℂ (R.E n)) :
    (R.phase hw hd hz he).Solves (fun j => z^j • U j) (fun j => z^j • Y j) := by
  intro n
  dsimp only
  rw [h n, smul_add, smul_sum]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hjn : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  change z^n • ((R.p (n-j):ℂ) • R.E (n-j) (Y j)) =
    (R.p (n-j):ℂ) • z^(n-j) • R.E (n-j) (z^j • Y j)
  rw [(he _).map_smul, smul_comm (z^n) _, ← mul_smul (z^(n-j)), ← pow_add,
    Nat.sub_add_cancel hjn]

/-- The closed-disk identity for the absolutely convergent series in
the renewal lemma. -/
theorem Solves.transform (h : R.Solves U Y) (hw : 0 < w) (hd : 0 < D)
    (hz : ‖z‖ ≤ 1) (he : ∀ n, IsLinearMap ℂ (R.E n)) (hu : Summable fun n => ‖U n‖) :
    (∑' j, z^j • Y j) - R.transition hw hd hz he (∑' j, z^j • Y j) = ∑' j, z^j • U j :=
  (h.power hw hd hz he).equation hw hd (summable_phase hz hu).1

end Kpz.ThermalCurrent.Renewal
