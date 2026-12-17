import Kpz.ThermalCorrected.OpenPartition

/-!
# A zero-free disk for a complex perturbation of an open chain

Successive volume ratios are boundary observables. Their sensitivity
to adding a remote site is exponentially small uniformly on each
bounded real parameter interval. Applying the adjacent-volume criterion
gives a common disk without restricting the perturbation to a conserved
operator.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalState Kpz.ThermalHierarchy Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology

namespace Kpz.Yangian.Thermodynamic
open Kpz.ThermalState.Block

variable {d : ℕ} [NeZero d] {η : Bond d} {L M : ℝ}

private theorem factor_le (h : ‖η.h‖ ≤ M) :
    correctionBound η 1 ≤ 2 * Real.exp (2 * (4 * M) * Real.exp (4*M)) := by
  unfold correctionBound localityFactor
  rw [abs_one, mul_one]
  have hm := (norm_nonneg _).trans h
  gcongr

private def restrictBuffer (B : Buffer M) (hl : 1 ≤ L) (hu : L ≤ M) : Buffer L where
  s := B.s
  q := B.q
  one_le := hl
  positive := B.positive
  rate := B.rate
  small_rate := B.small_rate
  small_error := by
    have hl' : 0 < L := one_pos.trans_le hl
    refine le_trans ?_ (B.small_error.trans ?_)
    · unfold transferError testBound
      gcongr
    · unfold commonMass testBound
      gcongr
  absorb := by
    have hl' : 0 < L := one_pos.trans_le hl
    refine le_trans ?_ B.absorb
    have hq := B.qpos
    unfold commonMass testBound
    gcongr

private theorem restrict_change (B : Buffer M) (hl : 1 ≤ L) (hu : L ≤ M) :
    (restrictBuffer B hl hu).change ≤ B.change := by
  have hl' : 0 < L := one_pos.trans_le hl
  have hm := hl'.trans_le hu
  have hq := B.qpos
  unfold Buffer.change Buffer.coeff Buffer.single Buffer.amplitude testBound
  simp only [restrictBuffer]
  gcongr

def inverseRatio (η : Bond d) (n : ℕ) := Z η 1 (n+1) / Z η 1 (n+2)

theorem inverseRatio_bounds (hη : correctionBound η 1 ≤ M) (n : ℕ) :
    M⁻¹ ≤ inverseRatio η n ∧ inverseRatio η n ≤ M := by
  have hp := one_pos.trans_le (one_le_correctionBound η 1)
  have h := one_div_le_one_div_of_le hp hη
  rw [one_div, one_div] at h
  exact ⟨h.trans (ratio_lower η 1 (n+1)), (ratio_upper η 1 (n+1)).trans hη⟩

def ratioConstant (B : Buffer M) := B.q * ((2+B.change)*M)

theorem ratioConstant_nonneg (B : Buffer M) : 0 ≤ ratioConstant B := by
  have hm := one_pos.trans_le B.one_le
  have hq := B.qpos
  have hc := B.change_pos
  unfold ratioConstant
  positivity

theorem inverseRatio_change (B : Buffer M) (hη : correctionBound η 1 ≤ M) (n : ℕ) :
    |inverseRatio η (n+1) - inverseRatio η n| ≤ ratioConstant B * B.rho^n := by
  rw [abs_sub_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one B.rho_pos.le B.rho_lt.le (Nat.le_succ n)) (ratioConstant_nonneg B))
  apply B.unweight (by have := B.change_pos; have := one_pos.trans_le B.one_le; positivity)
  have hh := one_le_correctionBound η 1
  have hr := ratio_close η 1 (restrictBuffer B hh hη) (show n+1 ≤ n+2 by omega)
  apply hr.trans
  have hc' := B.change_pos
  have hc := (restrictBuffer B hh hη).change_pos
  have hm := one_pos.trans_le hh
  gcongr
  exact restrict_change B hh hη

private theorem div_compare {a b c e D : ℝ} (hm : 0 < M) (hD : 0 ≤ D)
    (hc : 0 < c) (hc' : c ≤ M) (hb : M⁻¹ ≤ b) (he : M⁻¹ ≤ e) (he' : e ≤ M)
    (h₁ : |a-c| ≤ D) (h₂ : |b-e| ≤ D) :
    |a/b - c/e| ≤ 2 * M^3 * D := by
  have h₃ := (inv_pos.mpr hm).trans_le hb
  have h₄ := (inv_pos.mpr hm).trans_le he
  have h₅ := mul_le_mul hb he (inv_nonneg.mpr hm.le) h₃.le
  rw [div_sub_div _ _ h₃.ne' h₄.ne', abs_div, abs_of_pos (mul_pos h₃ h₄),
    div_le_iff₀ (mul_pos h₃ h₄), show a*e-b*c = (a-c)*e - c*(b-e) by ring]
  refine (abs_sub _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ 2 * M^3 * D)))
  rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_pos h₄]
  exact (add_le_add (mul_le_mul h₁ he' h₄.le hD) (mul_le_mul hc' h₂ (abs_nonneg _) hm.le)).trans
    (by field_simp; linarith)

def ratioStep (η θ : Bond d) (n : ℕ) (x : ℝ) :=
  inverseRatio η n / inverseRatio (affineBond η θ x) n

theorem ratioStep_change (B : Buffer M) (hη : correctionBound η 1 ≤ M) (θ : Bond d)
    {x : ℝ} (hx : correctionBound (affineBond η θ x) 1 ≤ M) (n : ℕ) :
    |ratioStep η θ (n+1) x - ratioStep η θ n x| ≤ 2 * M^3 * ratioConstant B * B.rho^n := by
  have hm := one_pos.trans_le B.one_le
  have h := ratioConstant_nonneg B
  have hp := B.rho_pos
  rw [mul_assoc (2 * _)]
  exact div_compare hm (by positivity) (div_pos (Z_pos _ _ _) (Z_pos _ _ _))
    (inverseRatio_bounds hη n).2 (inverseRatio_bounds hx (n+1)).1
    (inverseRatio_bounds hx n).1 (inverseRatio_bounds hx n).2
    (inverseRatio_change B hη n) (inverseRatio_change B hx n)

theorem openPartition_Z (η θ : Bond d) (n : ℕ) (x : ℝ) :
    openPartition η θ n x = ((Z (affineBond η θ x) 1 (n+1) / Z η 1 (n+1) : ℝ) : ℂ) := by
  rw [openPartition, ← affineBond_HZ,
    (ratio_real (η.HZ_conjTranspose 0 (n+1))
      ((affineBond η θ x).HZ_conjTranspose 0 (n+1))).1, Z, Z, normalizer, normalizer]
  have hp : 0 < (Fintype.card (Cfg d (n+1)):ℝ) := by exact_mod_cast Fintype.card_pos
  rw [mul_div_mul_left _ _ (inv_pos.mpr hp).ne']

theorem openPartition_step (η θ : Bond d) (n : ℕ) (x : ℝ) :
    openPartition η θ (n+1) x = (ratioStep η θ n x:ℂ) * openPartition η θ n x := by
  rw [openPartition_Z, openPartition_Z, ratioStep, inverseRatio, inverseRatio,
    ← Complex.ofReal_mul]
  congr 1
  field_simp [(Z_pos η 1 (n+1)).ne', (Z_pos (affineBond η θ x) 1 (n+1)).ne',
    (Z_pos η 1 (n+2)).ne', (Z_pos (affineBond η θ x) 1 (n+2)).ne']

/-- A common locality bound on the interval of real parameters `[-1,1]`. -/
def affineControl (η θ : Bond d) :=
  2 * Real.exp (2 * (4 * (‖η.h‖+‖θ.h‖)) * Real.exp (4*(‖η.h‖+‖θ.h‖)))

theorem affineControl_base (η θ : Bond d) :
    correctionBound η 1 ≤ affineControl η θ :=
  factor_le (le_add_of_nonneg_right (norm_nonneg θ.h))

theorem affineControl_line (η θ : Bond d) {x : ℝ} (hx : |x| ≤ 1) :
    correctionBound (affineBond η θ x) 1 ≤ affineControl η θ :=
  factor_le (affineBond_cost η θ hx)

theorem openPartition_regular (η θ : Bond d) : Regular (openPartition η θ) := by
  let M := affineControl η θ
  have h := affineControl_base η θ
  obtain ⟨B⟩ := buffer_exists ((one_le_correctionBound η 1).trans h)
  have hm : 0 < M := one_pos.trans_le B.one_le
  have hc := ratioConstant_nonneg B
  refine (openPartition_normalized η θ).regular_of_step (f := ratioStep η θ)
    (C := 2 * M^3 * ratioConstant B) one_pos (by positivity) B.rho_pos B.rho_lt ?_ ?_
  · exact Eventually.of_forall fun n x _ => openPartition_step η θ n x
  · exact Eventually.of_forall fun n _ hx =>
      ratioStep_change B h θ (affineControl_line η θ hx) n

end Kpz.Yangian.Thermodynamic

