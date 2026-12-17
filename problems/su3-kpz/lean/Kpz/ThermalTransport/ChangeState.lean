import Kpz.ThermalTransport.EndLayers

/-!
# Changing a boundary term in a finite Gibbs state

The expectation of a fixed observable changes by a connected
correlation with the ratio of Gibbs weights. The inverse ratio bounds
the change of normalization. The corresponding second moment estimate
also uses the ratio at half the inverse temperature.
-/

noncomputable section
open Matrix Kpz.Lax Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.Auxiliary

section General

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (H K : Matrix ι ι ℂ) (β : ℝ) (A : Matrix ι ι ℂ)

/-- Relative weight, in the order appropriate to a left insertion. -/
def relative := weight H (-β) * weight K β

theorem relative_mul : weight H β * relative H K β = weight K β := by
  rw [relative,← Matrix.mul_assoc,weight_mul_neg,Matrix.one_mul]

theorem normalizer :
    gibbs H β (relative H K β) = partition K β / partition H β := by
  rw [gibbs,relative_mul,partition,partition]

variable [Nonempty ι]

theorem change (hH : Hᴴ = H) (hK : Kᴴ = K) :
    gibbs K β A - gibbs H β A =
      connected H β (relative H K β) A * gibbs K β (relative K H β) := by
  have h₀ := partition_ne_zero H β hH
  have h₁ := partition_ne_zero K β hK
  rw [connected,normalizer,normalizer,gibbs,gibbs,gibbs,
    ← Matrix.mul_assoc,relative_mul]
  field_simp

theorem factor_bound (hK : Kᴴ = K) :
    (partition H β).re / (partition K β).re ≤ ‖relative K H β‖ := by
  have h := norm_gibbs_le K (relative K H β) β hK
  rw [normalizer,norm_div,show ‖partition K β‖ = (partition K β).re by
    rw [← Complex.re_add_im (partition K β),partition_im K β hK,Complex.ofReal_zero,
      zero_mul,add_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (partition_pos K β hK),
      Complex.ofReal_re]] at h
  exact (div_le_div_of_nonneg_right (Complex.re_le_norm _) (partition_pos K β hK).le).trans h

omit [Nonempty ι] in
theorem rep_change :
    ‖Weighted.rep K β A‖ ≤ ‖relative H K (β/2)‖ * ‖Weighted.rep H β A‖ := by
  have e := hr_mul_le (D := (relative H K (β/2))ᴴ) (norm_nonneg _) (fun v =>
    Matrix.l2_opNorm_mulVec _ ((EuclideanSpace.equiv ι ℂ).symm v))
    (A * weight H (β/2))ᴴ
  rw [Matrix.l2_opNorm_conjTranspose,hr_conjTranspose,← Matrix.conjTranspose_mul,
    hr_conjTranspose,Matrix.mul_assoc,relative_mul] at e
  exact e

theorem second_moment (hH : Hᴴ = H) (hK : Kᴴ = K) :
    (gibbs K β (Aᴴ * A)).re ≤
      (‖relative H K (β/2)‖^2 * ‖relative K H β‖) * (gibbs H β (Aᴴ * A)).re := by
  have h₀ := partition_pos H β hH
  have h₁ := partition_pos K β hK
  rw [gibbs_norm_sq K A β hK,gibbs_norm_sq H A β hH]
  calc
    _ ≤ (‖relative H K (β/2)‖ * ‖Weighted.rep H β A‖)^2 / (partition K β).re :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (rep_change H K β A) 2) h₁.le
    _ = (‖relative H K (β/2)‖^2 * ((partition H β).re / (partition K β).re)) *
        (‖hsEquiv (A * weight H (β/2))‖^2 / (partition H β).re) := by
      change (‖relative H K (β/2)‖ * ‖hsEquiv (A * weight H (β/2))‖)^2 / _ = _
      field_simp
    _ ≤ _ := by gcongr; exact factor_bound _ _ _ hK

end General

section Physical

variable {α ι : Type} [Nonempty α] [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable (H : Matrix ι ι ℂ) (M : Matrix (α × ι) (α × ι) ℂ)
    (β : ℝ) (A : Matrix ι ι ℂ)

theorem connected_joint :
    connected (siteHom α ι H) β M (siteHom α ι A) = connected H β (ptrA M) A := by
  rw [connected,connected,gibbs_joint,gibbs_joint,gibbs_joint,
    Kpz.Rows.Finite.ptrA_mul_siteHom,Kpz.Rows.Gate.ptrA_siteHomG]

end Physical
end Kpz.ThermalTransport.Auxiliary
