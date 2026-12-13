import Kpz.Profile.ScatterCircle

/-!
# Short rotation decompositions of unitaries

The spectral projections of a unitary matrix give at most one rotation
per eigenvalue. The total angle therefore costs at most a fixed multiple
of the matrix size times the operator distance to the identity.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Real
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

variable {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]

lemma argument_bound {z : ℂ} (hz : ‖z‖ = 1) : |z.arg| ≤ π * ‖z - 1‖ := by
  have he : ‖z - 1‖ ^ 2 = 4 * |sin (z.arg / 2)| ^ 2 := by
    rw [Complex.norm_sub_sq_eq_norm_sub_norm_sq_add, hz, norm_one, Complex.arg_one,
      sub_zero, sq_abs]
    ring
  have hi : |sin (z.arg / 2)| ≤ ‖z - 1‖ := by
    nlinarith [sq_nonneg |sin (z.arg / 2)|, norm_nonneg (z - 1)]
  have hs : |z.arg / 2| ≤ π / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (Complex.abs_arg_le_pi _) (by norm_num)
  have hm := (Real.mul_abs_le_abs_sin hs).trans hi
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hm
  calc
    _ = π * (2 / π * (|z.arg| / 2)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hm pi_pos.le

variable (u : unitaryGroup d ℂ)

lemma spectral_arg {z : ℂ} (hz : z ∈ spectrum ℂ u.val) :
    ‖z‖ = 1 ∧ |z.arg| ≤ π * ‖u.val - 1‖ := by
  have hnorm : ‖z‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using
      (Unitary.spectrum_subset_circle (𝕜 := ℂ) u hz)
  have hm : z - 1 ∈ spectrum ℂ (u.val - 1) := by
    rw [spectrum.mem_iff, map_sub, map_one, sub_sub_sub_cancel_right]
    exact spectrum.mem_iff.mp hz
  exact ⟨hnorm, (argument_bound hnorm).trans
    (mul_le_mul_of_nonneg_left (spectrum.norm_le_norm_of_mem hm) pi_pos.le)⟩

/-- Spectral projection at an individual point of the finite spectrum. -/
def eigenPlane (z : ℂ) : Plane d := by
  let g (t : ℂ) : ℂ := if t = z then 1 else 0
  have hc := u.val.finite_spectrum.continuousOn g
  refine ⟨cfc g u.val, ⟨?_, ?_⟩⟩
  · change cfc g u.val * cfc g u.val = _
    rw [← cfc_mul g g u.val hc hc]
    apply cfc_congr
    intro t _
    by_cases h : t = z <;> simp [g, h]
  · change star (cfc g u.val) = _
    rw [← cfc_star]
    apply cfc_congr
    intro t _
    by_cases h : t = z <;> simp [g, h]

lemma angular_spectral {z : ℂ} (hz : z ∈ spectrum ℂ u.val) :
    angular (eigenPlane u z) z.arg = cfc (fun t : ℂ => if t = z then z else 1) u.val := by
  let g (t : ℂ) : ℂ := if t = z then 1 else 0
  have hc (f : ℂ → ℂ) := u.val.finite_spectrum.continuousOn f
  have he : Complex.exp ((z.arg : ℂ) * Complex.I) = z := by
    simpa [(spectral_arg u hz).1] using Complex.norm_mul_exp_arg_mul_I z
  change 1 - cfc g u.val + Complex.exp ((z.arg : ℂ) * Complex.I) • cfc g u.val = _
  rw [he, ← cfc_one ℂ u.val, ← cfc_sub 1 g u.val (hc _) (hc _),
    ← cfc_const_mul z g u.val (hc _), ← cfc_add u.val _ _ (hc _) (hc _)]
  apply cfc_congr
  intro t _
  by_cases h : t = z <;> simp [g, h]

lemma spectrum_card : (u.val.finite_spectrum.toFinset).card ≤ Fintype.card d := by
  classical
  have hs : u.val.finite_spectrum.toFinset ⊆ u.val.charpoly.roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots u.val.charpoly_monic.ne_zero,
      ← Matrix.mem_spectrum_iff_isRoot_charpoly]
    simpa using hz
  exact (Finset.card_le_card hs).trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans_eq u.val.charpoly_natDegree_eq_dim))

end Kpz.Profile.Scatter
