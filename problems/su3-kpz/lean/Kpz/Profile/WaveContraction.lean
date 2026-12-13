import Kpz.Profile.WaveIntertwining

/-!
# One-step contraction at all real rapidities

The off-diagonal scaling is valid for the full Casimir projections.
Thus the decrease proved at zero rapidity yields contraction of the
quadratic form at every real argument. Orthogonality for the total
generators extends the estimate from one eigenspace to all auxiliaries.
-/
noncomputable section
open Matrix
open scoped Kronecker
namespace Kpz.Profile.Casimir

open Kpz.CurrentBound Kpz.LaxFamily
variable {α : Type} [Fintype α] [DecidableEq α]
variable {N d : ℕ} {S : Kpz.LaxFamily.Setting N d}
variable {A : Rep S.𝔤 α} {c c₀ W : ℝ} {Y : Matrix α α ℂ}

/-- Fractional decrease of the potential in a single step. -/
def decrease (d W u : ℝ) := rapidityRatio W u ^ 2 / (2*potentialScale d W)

lemma decrease_pos {d : ℝ} (hd : 1 ≤ d) (hw : 0 < W) (u : ℝ) : 0 < decrease d W u :=
  div_pos (pow_pos (rapidityRatio_pos hw _) _) (mul_pos (by norm_num) (scale_pos hd hw))

lemma decrease_le_one {d : ℝ} (hd : 1 ≤ d) (hw : 0 < W) (u : ℝ) :
    0 ≤ 1 - decrease d W u :=
  decay_factor hd hw (pow_le_one₀ (rapidityRatio_pos hw u).le (rapidityRatio_le_one hw u))

lemma weight_rapidity (hw : 0 < W)
    (hz : Zof A 2 c₀ * Zof A 2 c₀ = (W:ℂ) • 1) (u : ℝ)
    (hc : A.cas Y = (c:ℂ) • Y) (j : Mode A) (hj : value A j ≠ c) :
    weights A (vcj (Rof A 2 c₀ W u) Y) j =
      rapidityRatio W u ^ 2 * weights A (vcj (Rof A 2 c₀ W 0) Y) j := by
  unfold weights part
  rw [liftLin_apply,liftLin_apply,vcj_apply,vcj_apply,
    off_diagonal_amplitude hw hz u (component A j) (component_equivariant A j)
      (component_other A hc (Ne.symm hj)),hn_smul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,mul_div_assoc]

variable [NeZero d]

lemma normalized_contraction [Nonempty α] (hS : IsDefiningSU S) (hw : 0 < W)
    (hz : Zof A 2 c₀ * Zof A 2 c₀ = (W:ℂ) • 1) (u : ℝ)
    (hy : hn Y = 1) (hc : A.cas Y = (c:ℂ) • Y) :
    jointForm A W (vcj (Rof A 2 c₀ W u) Y) ≤
      (1 - decrease d W u) * d * potential d W c := by
  have hu (r : ℝ) := Rof_unitary A 2 c₀ W r (by positivity) hz
  by_cases h₀ : c = 0
  · rw [h₀,Complex.ofReal_zero,zero_smul] at hc
    have he : vcj (Rof A 2 c₀ W u) Y = Y ⊗ₖ 1 := by
      rw [vcj_apply,scalar_of_zero hc,smul_kronecker,one_kronecker_one,
        Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,(hu u).1]
    rw [h₀,potential_zero,mul_zero,he,jointForm]
    apply le_of_eq
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : value A j = 0
    · rw [hj,potential_zero,zero_mul]
    have hY : A.cas Y = ((0:ℝ):ℂ) • Y := by rw [hc,Complex.ofReal_zero,zero_smul]
    rw [part,liftLin_apply,liftL_kron,component_other A hY (Ne.symm hj),zero_kronecker]
    simp [hn]
  have hp : 0 ≤ c := by
    have he := energy A hc
    rw [hy,one_pow,mul_one] at he
    rw [← he]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hg : 1/2 ≤ c := by
    have h := eigenvalue_gap A hy hc (lt_of_le_of_ne hp (Ne.symm h₀))
    rw [hS.Cadj (dimension_pos hS)] at h
    have hd : 2 ≤ (d:ℝ) := by exact_mod_cast S.two_le
    linarith
  have hs (r : ℝ) : ∑ j, weights A (vcj (Rof A 2 c₀ W r) Y) j = 1 := by
    apply weight_mass
    rw [image_energy (hu r).2,hy,one_pow,mul_one]
  have h := potential_decay (d_one S) hw hg (weight_nonneg _ _) (value_nonneg A)
    (hs 0) (mean_casimir hS hw hz hy hc) (weighted_variance hS hw hz hy hc hp)
    (sq_nonneg _) (hs u) (weight_rapidity hw hz u hc)
  unfold weights at h
  simp only [← mul_div_assoc,mul_comm _ (potential _ _ _),← Finset.sum_div] at h
  rw [div_le_iff₀ (dimension_real S)] at h
  unfold jointForm decrease
  exact h.trans_eq (by ring)

omit [NeZero d] in
lemma joint_smul {β : Type} [Fintype β] [DecidableEq β] (A : Rep S.𝔤 α) (W : ℝ)
    (z : ℂ) (X : Matrix (α × β) (α × β) ℂ) :
    jointForm A W (z • X) = ‖z‖^2 * jointForm A W X := by
  unfold jointForm
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul,hn_smul,mul_pow,mul_left_comm]

lemma mode_contraction [Nonempty α] (hS : IsDefiningSU S) (hw : 0 < W)
    (hz : Zof A 2 c₀ * Zof A 2 c₀ = (W:ℂ) • 1) (u : ℝ)
    (hc : A.cas Y = (c:ℂ) • Y) :
    jointForm A W (vcj (Rof A 2 c₀ W u) Y) ≤
      (1 - decrease d W u) * d * (potential d W c * hn Y^2) := by
  by_cases h : hn Y = 0
  · rw [h,hn_eq_zero h,map_zero]
    simp [jointForm,hn]
  let B := (↑(hn Y):ℂ)⁻¹ • Y
  have hb : hn B = 1 := by
    unfold B
    rw [hn_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn_nonneg _),
      inv_mul_cancel₀ h]
  have hB : A.cas B = (c:ℂ) • B := by unfold B; rw [Rep.cas_smul,hc,smul_comm]
  have he : Y = (↑(hn Y):ℂ) • B := (smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr h) Y).symm
  conv_lhs => rw [he,map_smul,joint_smul,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact (mul_le_mul_of_nonneg_left (normalized_contraction hS hw hz u hb hB)
    (sq_nonneg _)).trans_eq (by ring)

/-- The finite fresh-site contraction for a representation with only
two interaction eigenvalues. -/
theorem single_step [Nonempty α] (hS : IsDefiningSU S) (hw : 0 < W)
    (hz : Zof A 2 c₀ * Zof A 2 c₀ = (W:ℂ) • 1) (u : ℝ) (Y : Matrix α α ℂ) :
    jointForm A W (vcj (Rof A 2 c₀ W u) Y) ≤
      (1 - decrease d W u) * d * auxiliaryForm A W Y := by
  have hu := Rof_unitary A 2 c₀ W u (by positivity) hz
  have hJ (b : Fin N) :
      Rof A 2 c₀ W u * total A b = total A b * Rof A 2 c₀ W u :=
    Rof_comm_of A _ _ _ _ _ (Xof_comm_E A b)
  rw [joint_decompose hu.1 hu.2 hJ,auxiliaryForm,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mode_contraction hS hw hz u (component_eigen A i Y)

theorem inverse_step [Nonempty α] (hS : IsDefiningSU S) (hw : 0 < W)
    (hz : Zof A 2 c₀ * Zof A 2 c₀ = (W:ℂ) • 1) (u : ℝ) (Y : Matrix α α ℂ) :
    jointForm A W (vcj (Rof A 2 c₀ W u)ᴴ Y) ≤
      (1 - decrease d W u) * d * auxiliaryForm A W Y := by
  have h := single_step hS hw hz (-u) Y
  rw [gate_inverse_formula,vcj_apply,conjTranspose_neg,Matrix.neg_mul,Matrix.neg_mul,
    Matrix.mul_neg,neg_neg]
  rwa [vcj_apply,decrease,rapidityRatio,neg_sq] at h

end Kpz.Profile.Casimir
