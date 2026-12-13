module

public import Quench.Potts.Pressure.FactorField

/-!
# From a boundary factorization to the scalar normalization on the strip
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Factor

open Real

variable {l : ℝ} {z : ℂ}

theorem curve_bound (hz : z ∈ band) : ‖curve z‖ ≤ (1+|z.im|)^2 := by
  obtain ⟨ha,hb⟩ := hz
  rw [curve,norm_mul, sq]
  have h : ‖z‖ ≤ 1+|z.im| := by
    refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
    rw [abs_of_nonneg ha]
    exact add_le_add hb le_rfl
  refine mul_le_mul h ((Complex.norm_le_abs_re_add_abs_im _).trans ?_) (norm_nonneg _) (by positivity)
  rw [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,zero_sub,abs_neg,
    abs_of_nonneg (sub_nonneg.mpr hb)]
  linarith

theorem vertical_complement (l : ℝ) : Vertical fun z => amplitude l (1-z) :=
  Vertical.amp l (f := fun z => 1-z) (by
    intro z hz
    obtain ⟨ha,hb⟩ := hz
    simp [band]
    constructor <;> linarith)

namespace Field

variable (F : Field)

/-- Identifying the real part on the imaginary axis suffices. -/
def Boundary (l : ℝ) : Prop :=
  ∀ z : ℂ, z.re = 0 → (F.f (curve z)).re = 2 * log ‖amplitude l (1-z)‖

theorem growth (hl : 0 ≤ l) (hl' : l < π/2) (h : F.Boundary l) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ band, (F.φ z).re ≤ B*(1+|z.im|) := by
  obtain ⟨B,hB,hb⟩ := vertical_complement l
  refine ⟨8*B,by positivity,fun z hz => ?_⟩
  let y := 1+|z.im|
  have hup := F.upper _ y (curve_nonneg hz) (curve_bound hz)
  rw [h _ (point_re y)] at hup
  have ht := hb _ (band_of_left (point_re y))
  have hm : point y ∈ Inversion.strip := by simp [Inversion.strip]
  have hc := (Real.log_le_iff_le_exp (norm_pos_iff.mpr (amplitude_ne hl hl' hm))).mpr ht
  rw [point_im, abs_of_nonneg (by unfold y; positivity : 0 ≤ y)] at hc
  unfold φ
  dsimp [y] at *
  nlinarith [abs_nonneg z.im]

def bulk (hl : 0 ≤ l) (hl' : l < π/2) (h : F.Boundary l) : Bulk l where
  φ := F.φ
  slope := (deriv F.φ 0).re
  analytic _ hz := F.analytic_curve hz
  zero := F.φ_zero
  deriv := F.φ_deriv
  edge := h
  nonneg _ hz := F.nonneg _ (curve_nonneg hz)
  symmetry _ hz := F.φ_reflect hz
  growth := F.growth hl hl' h

theorem rational : (single (le_refl 1)).Boundary 0 := by
  intro z hz
  have he : ‖amplitude 0 (1-z)‖^2 = 1 + (z.im/1)^2 := by
    simp [amplitude,Inversion.wave,Complex.sq_norm,Complex.normSq_apply,hz]
    ring
  change (potential 1 (curve z)).re = _
  rw [potential_edge (le_refl 1) hz,data,← he,Real.log_pow]
  norm_num

end Field

/-- The rational four-state limit has only one positive pole in the product. -/
def four : Bulk 0 :=
  (Field.single (le_refl 1)).bulk le_rfl (by positivity) Field.rational

end Quench.Potts.Factor
end
