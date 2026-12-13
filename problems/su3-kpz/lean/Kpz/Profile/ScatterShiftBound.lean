import Kpz.Profile.ScatterFusionLimit

/-!
# Bound for the transported relative generator

The conjugated second spin differs from the second spin by a
resolvent times the relative generator. The unit separation of the
spectrum from zero gives the dependence on the distance to the edge
of the strip without estimating the exchange or its inverse.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {Z Y V W B : Matrix ι ι ℂ} {t r : ℝ}

lemma shift_distance (_ht : |t| < 1) {z : ℝ} (hz : 1 ≤ |z|) : 1 - |t| ≤ |z-t| := by
  linarith [abs_sub_abs_le_abs_sub z t]

lemma resolvent_exists (hZ : Z.IsHermitian) (hg : AwayFromZero Z) (ht : |t| < 1) :
    ∃ M : Matrix ι ι ℂ, M * (Z - (t : ℂ) • 1) = 1 ∧ ‖M‖ ≤ (1 - |t|)⁻¹ := by
  let f : ℝ → ℝ := fun z => (z-t)⁻¹
  have h₀ : 0 < 1 - |t| := sub_pos.mpr ht
  refine ⟨cfc f Z, ?_, ?_⟩
  · apply Matrix.ext_of_mulVec_single
    intro i
    refine hermitian_test (W := LinearMap.eqLocus (cfc f Z * (Z - (t:ℂ) • 1)).mulVecLin
      (1 : Matrix ι ι ℂ).mulVecLin) hZ ?_ (Pi.single i 1)
    intro v hv z hz
    have hn : z-t ≠ 0 := abs_pos.mp (h₀.trans_le (shift_distance ht (hg v hv z hz)))
    change (cfc f Z * (Z - (t:ℂ) • 1)) *ᵥ v = (1 : Matrix ι ι ℂ) *ᵥ v
    rw [← mulVec_mulVec, sub_mulVec, smul_mulVec, one_mulVec, hz, ← sub_smul,
      mulVec_smul, cfc_on_vector hZ _ hz, smul_smul, ← Complex.ofReal_sub,
      ← Complex.ofReal_mul, show (z-t)*f z = 1 from mul_inv_cancel₀ hn,
      Complex.ofReal_one, one_smul]
  apply norm_cfc_le (inv_nonneg.mpr h₀.le)
  intro z hz
  rw [hZ.spectrum_real_eq_range_eigenvalues] at hz
  obtain ⟨i,rfl⟩ := hz
  have hv := hZ.mulVec_eigenvectorBasis i
  have hn := (WithLp.ofLp_eq_zero 2).ne.mpr (hZ.eigenvectorBasis.orthonormal.ne_zero i)
  have he := hg _ hn (hZ.eigenvalues i) (by rw [Complex.coe_smul]; exact hv)
  rw [Real.norm_eq_abs]
  unfold f
  rw [abs_inv]
  simpa only [one_div] using one_div_le_one_div_of_le h₀ (shift_distance ht he)

lemma RelativeTransport.relative_equation (h : RelativeTransport V Z Y t)
    (hc : Commute V Z) (hw : W * V = 1) :
    (Z - (t:ℂ) • 1) * (W * Y * V - Y) = (2 * (t:ℂ)) • Y := by
  have hs : Commute V (Z - (t:ℂ) • 1) :=
    hc.sub_right ((Commute.one_right _).smul_right _)
  apply (IsUnit.of_mul_eq_one W (mul_eq_one_comm.mp hw)).mul_left_cancel
  rw [← Matrix.mul_assoc, hs.eq, Matrix.mul_assoc, Matrix.mul_sub, ← Matrix.mul_assoc V,
    ← Matrix.mul_assoc V, mul_eq_one_comm.mp hw, Matrix.one_mul, Matrix.mul_sub, ← Matrix.mul_assoc,
    ← h, ← Matrix.mul_assoc _ V Y, ← hs.eq, Matrix.mul_assoc V]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_add,
    Matrix.mul_sub, Matrix.mul_smul]
  module

lemma RelativeTransport.second_equation (h : RelativeTransport V Z Y t)
    (hc : Commute V Z) (hw : W * V = 1) (hb : Z - Y = (2:ℂ) • B) :
    (Z - (t:ℂ) • 1) * (W * B * V - B) = -(t:ℂ) • Y := by
  have he : W * Z * V = Z := by rw [Matrix.mul_assoc, ← hc.eq, ← Matrix.mul_assoc, hw, Matrix.one_mul]
  have h₂ := h.relative_equation hc hw
  apply smul_right_injective (M := Matrix ι ι ℂ) (two_ne_zero : (2:ℂ) ≠ 0)
  dsimp only
  rw [← Matrix.mul_smul, smul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul, ← hb, Matrix.mul_sub W,
    Matrix.sub_mul (W*Z), he, sub_sub_sub_cancel_left, ← neg_sub (W*Y*V) Y, Matrix.mul_neg, h₂, smul_smul]
  module

lemma RelativeTransport.second_bound (h : RelativeTransport V Z Y t)
    (hc : Commute V Z) (hw : W * V = 1) (hb : Z - Y = (2:ℂ) • B)
    (hZ : Z.IsHermitian) (hg : AwayFromZero Z) (ht : |t| < 1)
    (hB : ‖B‖ ≤ r) (hY : ‖Y‖ ≤ 2*r) :
    ‖W * B * V‖ ≤ 3*r / (1 - |t|) := by
  obtain ⟨M,hm,hM⟩ := resolvent_exists hZ hg ht
  have he := congrArg (M * ·) (h.second_equation hc hw hb)
  rw [← Matrix.mul_assoc, hm, Matrix.one_mul] at he
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (W * B * V) B 0
  rw [sub_zero, sub_zero, he] at h₁
  have hr : 0 ≤ r := (norm_nonneg B).trans hB
  have hδ : 0 < 1 - |t| := sub_pos.mpr ht
  have hy : ‖-(t:ℂ) • Y‖ ≤ 2*r := by
    rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.le).trans hY
  refine h₁.trans ((add_le_add ((norm_mul_le _ _).trans (mul_le_mul hM hy
    (norm_nonneg _) (inv_nonneg.mpr hδ.le))) hB).trans ?_)
  rw [← div_eq_inv_mul, div_add' _ _ _ hδ.ne', div_le_div_iff_of_pos_right hδ]
  nlinarith [abs_nonneg t]

end Kpz.Profile.Scatter
