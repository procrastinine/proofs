import Kpz.ThermalRegister.CutImagBlocks
import Kpz.ThermalRegister.BoundaryBias

/-!
# Imaginary time in the thermal norm of a cut

Two relative Gibbs weights compare imaginary-time evolutions. Only
the right multiplier incurs a further imaginary-time conjugation,
which is itself a product of two relative weights.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

open Kpz.Profile (normalizedHS normalizedHS_nonneg)
open MeasureTheory
open scoped Interval

variable [Nonempty α] (F H X : Matrix α α ℂ) (β : ℝ)

omit [Nonempty α] in
lemma imaginary_relative (t : ℝ) :
    imaginary F (β/2) (relative F H t) = relative F H (t+β/2) * relative H F (β/2) := by
  rw [imaginary,relative,relative,relative,← Matrix.mul_assoc (weight F _),
    ← weight_add,show -(β/2)+ -t = -(t+β/2) by ring,weight_add H t,
    Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,
    ← Matrix.mul_assoc (weight H (β/2)),weight_mul_neg,Matrix.one_mul]

lemma thermal_imag_transfer (hf : Fᴴ = F) (t : ℝ) {D : ℝ}
    (h₁ : ‖relative H F t‖ ≤ D) (h₂ : ‖relative F H (t+β/2)‖ ≤ D)
    (h₃ : ‖relative H F (β/2)‖ ≤ D) :
    thermalNorm F β (imaginary H t X) ≤ D^3 * thermalNorm F β (imaginary F t X) := by
  have hd := (norm_nonneg _).trans h₁
  rw [imaginary_transfer F H]
  have hu := thermalNorm_right F β (relative H F t * imaginary F t X) (relative F H t) hf
  rw [imaginary_relative] at hu
  refine hu.trans ((mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul h₂ h₃ (norm_nonneg _) hd))
    ((thermalNorm_left _ _ _ _ hf).trans (mul_le_mul_of_nonneg_right h₁
      (thermalNorm_nonneg _ _ _))) (thermalNorm_nonneg _ _ _) (mul_nonneg hd hd)).trans ?_)
  exact le_of_eq (by ring)

lemma thermal_average (hh : Hᴴ = H) {D : ℝ}
    (h : ∀ t : ℝ, |t| ≤ |β| → thermalNorm H β (imaginary H t X) ≤ D) :
    thermalNorm H β (imagAverage H β X) ≤ D := by
  have hz := Real.sqrt_pos.mpr (partition_pos H β hh)
  rw [thermalNorm_rep _ _ _ hh,imagAverage_map,div_le_iff₀ hz]
  have he (a : ℝ) (ha : a ∈ Set.uIoc (0:ℝ) 1) :
      ‖Weighted.rep H β (imaginary H (-(a*β)) X)‖ ≤ D * Real.sqrt (partition H β).re := by
    rw [Set.uIoc_of_le zero_le_one] at ha
    have ht : |-(a*β)| ≤ |β| := by
      rw [abs_neg,abs_mul,abs_of_nonneg ha.1.le]
      exact mul_le_of_le_one_left (abs_nonneg _) ha.2
    have hu := h _ ht
    rwa [thermalNorm_rep _ _ _ hh,div_le_iff₀ hz] at hu
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const he

variable [NeZero d] (η : Bond d) {B : ℝ}

lemma freePrice_time {t θ : ℝ} (hb : 0 ≤ B) (ht : |t| ≤ |θ|) :
    freePrice η t B ≤ freePrice η θ B := by
  dsimp only [freePrice,splitPrice,price,correctionBound,localityFactor]
  simp only [abs_neg]
  gcongr

def imagCost (B : ℝ) := freeCost η β B * freePrice η (2*β) B ^ 3 * freeImagCost β η

lemma imagCost_pos (B : ℝ) : 0 < imagCost β η B :=
  mul_pos (mul_pos (freeCost_pos _ _ _) (pow_pos (freePrice_pos _ _ _) _)) (freeImagCost_pos _ _)

end Auxiliary

namespace Train

open Kpz.Profile (normalizedHS normalizedHS_nonneg)
variable [NeZero d] [Nonempty α] {η : Bond d} (T : Train η R) (β : ℝ) {B : ℝ}

lemma imaginary_rms (hB : T.B ≤ B) {t : ℝ} (ht : |t| ≤ |β|)
    {X : Joint α d (edges n+1)} (hx : Middle n 1 X) :
    T.rms β n (imaginary (T.centre n) t X) ≤ imagCost β η B * normalizedHS X := by
  have hb := (T.local_term 0 false).nonneg.trans hB
  have hs : |β/2| ≤ |β| := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith [abs_nonneg β]
  have hp : |β| ≤ |2*β| := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith [abs_nonneg β]
  have hv : |t+β/2| ≤ |2*β| := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (abs_add_le _ _).trans (by linarith)
  have hu := thermal_imag_transfer (free η α (edges n)) (T.centre n) X β (free_herm _) t
    ((T.free_ratios t hB n).forward.trans (freePrice_time η hb (ht.trans hp)))
    ((T.free_ratios _ hB n).backward.trans (freePrice_time η hb hv))
    ((T.free_ratios _ hB n).forward.trans (freePrice_time η hb (hs.trans hp)))
  refine (T.thermal_to_rms β hB n _).trans ((mul_le_mul_of_nonneg_left
    (hu.trans (mul_le_mul_of_nonneg_left (hx.thermal_imaginary β η ht)
      (pow_nonneg (freePrice_pos _ _ _).le _))) (freeCost_pos _ _ _).le).trans ?_)
  exact le_of_eq (by unfold imagCost; ring)

lemma imagAverage_rms (hB : T.B ≤ B) {X : Joint α d (edges n+1)} (hx : Middle n 1 X) :
    T.rms β n (T.imagAverage β n X) ≤ imagCost β η B * normalizedHS X :=
  thermal_average _ _ _ (T.centre_herm n) (fun _ ht => T.imaginary_rms β hB ht hx)

end Train
end Kpz.ThermalTransport
