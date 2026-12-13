module

public import Quench.Thermal.TransferSeries

/-!
# The unique transfer measure of the thermal profile

The binomial expansion defines an actual positive measure for
0 < x < 1. Its heat transform has the sharp exponent 2x. Every
transfer representation of the normalized cylinder equals this
measure and in particular obeys h ≥ |l| + x.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped Real

namespace Quench.Thermal

open Complex
open scoped ENNReal

def exactTransfer (x : ℝ) : Measure Transfer :=
  Measure.sum fun i => ENNReal.ofReal (seriesMass x i) • Measure.dirac (level (x/2) i)

variable {x r b : ℝ} {τ : Measure Transfer} {C : ℝ → ℝ → ℝ}

theorem exactTransfer_ae (x : ℝ) {P : Transfer → Prop}
    (h : ∀ i, P (level (x/2) i)) : ∀ᵐ p ∂exactTransfer x, P p := by
  rw [exactTransfer,Measure.ae_sum_iff]
  intro i
  apply Measure.ae_smul_measure
  rw [ae_dirac_eq]
  exact h i

theorem exactTransfer_threshold (hx : 0 < x) :
    ∀ᵐ p ∂exactTransfer x, |(p.2:ℝ)| + x ≤ p.1 ∧ ClassAt x p := by
  refine exactTransfer_ae _ fun i => ?_
  have ha := (half_pos hx).le
  have hh := level_threshold ha i
  have hh' := level_class ha i
  rw [mul_div_cancel₀ _ two_ne_zero] at hh hh'
  exact ⟨hh,hh'⟩

theorem exactTransfer_wave (hx : 0 < x) (hx' : x < 1) (hr : 0 < r) (θ : ℝ) :
    Integrable (transferWave θ r) (exactTransfer x) := by
  refine integrable_sum_measure
    (fun i => (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top) ?_
  refine (transfer_series hx hr θ).summable.norm.congr fun i => ?_
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (seriesMass_pos hx hx' i).le,
    smul_eq_mul,norm_mul,norm_real,Real.norm_of_nonneg (seriesMass_pos hx hx' i).le]

theorem exactTransfer_spatial (hx : 0 < x) (hx' : x < 1) (hr : 0 < r) (θ : ℝ) :
    spatial (exactTransfer x) θ r = ↑(normalized x r θ) := by
  rw [spatial,exactTransfer,integral_sum_measure (exactTransfer_wave hx hx' hr θ),
    ← (transfer_series hx hr θ).tsum_eq]
  refine tsum_congr fun i => ?_
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (seriesMass_pos hx hx' i).le,
    real_smul]

theorem exactTransfer_heat (hx : 0 < x) (hx' : x < 1) (hr : 0 < r) :
    (∫ p, transferHeat r p ∂exactTransfer x) = normalized x r 0 := by
  have he : spatial (exactTransfer x) 0 r = ↑(∫ p, transferHeat r p ∂exactTransfer x) := by
    simp [spatial,transferWave,transferHeat,decay,← integral_complex_ofReal]
  exact ofReal_injective (he.symm.trans (exactTransfer_spatial hx hx' hr 0))

theorem center_gap (hr : 0 < r) (hs : r ≤ 1) :
    r^2 / Real.exp 1 ≤ 2*(Real.cosh r - 1) := by
  have hp := Real.exp_pos r
  have h₁ : r ≤ Real.exp r - 1 := by linarith [Real.add_one_le_exp r]
  have h₂ : 2*(Real.cosh r - 1) = (Real.exp r - 1)^2 / Real.exp r := by
    rw [Real.cosh_eq,Real.exp_neg]
    field_simp
    ring
  rw [h₂]
  exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hr.le h₁ 2) hp (Real.exp_le_exp.mpr hs)

theorem exactTransfer_growth (hx : 0 < x) (hx' : x < 1) :
    TransferGrowth (exactTransfer x) (2*x) := by
  have hi := intensity_pos hx hx'
  refine ⟨fun s hs => ?_,(Real.exp 1)^x / intensity x,by positivity,fun s hs hs' => ?_⟩
  · simpa only [transferWave_norm,ofReal_re] using (exactTransfer_wave hx hx' hs 0).norm
  rw [exactTransfer_heat hx hx' hs,normalized,cylinder,Real.cos_zero,
    div_mul_eq_mul_div,Real.rpow_neg (by linarith [cylinder_gap hs 0,Real.cos_zero] :
      0 ≤ 2*(Real.cosh s - 1))]
  refine div_le_div_of_nonneg_right ?_ hi.le
  rw [inv_mul_eq_div,show 2*x = ((2:ℕ):ℝ)*x by norm_num,
    Real.rpow_natCast_mul hs.le,← Real.div_rpow (sq_nonneg _)
    (by linarith [cylinder_gap hs 0,Real.cos_zero] : 0 ≤ 2*(Real.cosh s-1))]
  have hp : 0 < 2*(Real.cosh s - 1) := by simpa using cylinder_gap hs 0
  refine Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hp).mpr ?_) hx.le
  rw [mul_comm]
  exact (div_le_iff₀ (Real.exp_pos _)).mp (center_gap hs hs')

theorem TransferGrowth.exact (h : TransferGrowth τ b) (he : Represents (spatial τ) C)
    (hx : 0 < x) (hx' : x < 1) (ha : Agree C (normalized x)) : τ = exactTransfer x :=
  h.ext (exactTransfer_growth hx hx') fun θ hθ r hr =>
    (he θ hθ r hr).trans ((congrArg Complex.ofReal (ha r hr.ne' ⟨hθ.1,hθ.2.le⟩)).trans
      (exactTransfer_spatial hx hx' hr θ).symm)

end Quench.Thermal
end
