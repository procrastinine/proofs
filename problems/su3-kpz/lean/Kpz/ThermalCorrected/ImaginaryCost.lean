import Kpz.ThermalRegister.CutPrimitive
import Kpz.ThermalRegister.CutMetric
import Kpz.ThermalCorrected.PairErasure

/-!
# A primitive for an imaginary-time average

A single Cauchy inequality compares the thermal norm halfway
along an imaginary-time segment with its two endpoints. Iterating
it permits the endpoint farthest from the origin to be estimated
in operator norm.
-/

noncomputable section

open Matrix MeasureTheory Filter Set Kpz.ThermalCurrent Kpz.ThermalState Kpz.Singlet Kpz.Lax
open scoped Topology InnerProductSpace ComplexConjugate

namespace Kpz.ThermalTransport

open timeSum

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {H K : Matrix ι ι ℂ} {β L : ℝ}

open scoped Matrix.Norms.L2Operator
open Kpz.Yangian.Corrected.Window Weighted

namespace FiniteRow

variable [Nonempty ι] {μ : Measure ℝ} {T D t : ℝ}

open Auxiliary

variable {X : M ι} {E R : ℝ}

def correction (H : M ι) (β : ℝ) (X : M ι) :=
  (Complex.I * β) • weightedMean firstWeight H β X

omit [Nonempty ι] in
theorem correction_derivative (H : M ι) (β : ℝ) (X : M ι) :
    spinDeriv H (correction H β X) = imagAverage H β X - X := by
  rw [correction,← weightedMean_one,← weighted_primitive]
  change Complex.I • (Kpz.LaxFamily.adM H (_ • _)) = _
  rw [map_smul,smul_smul,← mul_assoc,Complex.I_mul_I,neg_one_mul]

omit [Nonempty ι] in
theorem imaginary_square (hh : Hᴴ = H) (hk : Commute H K) (β t : ℝ) (X : M ι) :
    gibbs K β ((imaginary H t X)ᴴ * imaginary H t X) =
      gibbs K β (Xᴴ * imaginary H (t+t) X) := by
  rw [imaginary,imaginary,conjTranspose_mul,conjTranspose_mul,
    weight_conjTranspose H _ hh,weight_conjTranspose H _ hh,
    neg_add,weight_add,weight_add,Matrix.mul_assoc (weight H t),
    gibbs_cycle _ _ _ _ (commute_weight H t hk).symm]
  simp only [Matrix.mul_assoc]

theorem imaginary_half (hh : Hᴴ = H) (he : Kᴴ = K) (hk : Commute H K)
    (β t : ℝ) (X : M ι) :
    thermalNorm K β (imaginary H t X)^2 ≤
      thermalNorm K β X * thermalNorm K β (imaginary H (t+t) X) := by
  rw [thermalNorm_sq _ _ _ he,imaginary_square hh hk]
  exact (Complex.re_le_norm _).trans (thermalNorm_pair _ _ _ _ he)

theorem imaginary_iterate (hh : Hᴴ = H) (he : Kᴴ = K) (hk : Commute H K)
    (hd : 0 ≤ D) (hr : 0 ≤ R) (hx : thermalNorm K β X ≤ D) (m : ℕ)
    (hl : ‖imaginary H (2^m*t) X‖ ≤ D*R^(2^m)) :
    thermalNorm K β (imaginary H t X) ≤ D*R := by
  induction m generalizing t R with
  | zero =>
      simp only [pow_zero,one_mul,pow_one] at hl
      exact (thermalNorm_le _ _ _ he).trans hl
  | succ m ih =>
      have hu : ‖imaginary H (2^m*(t+t)) X‖ ≤ D*(R^2)^(2^m) := by
        rw [← two_mul,← mul_assoc,← pow_succ,← pow_mul,mul_comm 2,← pow_succ]
        exact hl
      have hy := ih (sq_nonneg R) hu
      refine le_of_sq_le_sq ((imaginary_half hh he hk β t X).trans
        ((mul_le_mul hx hy (thermalNorm_nonneg _ _ _) hd).trans_eq ?_)) (by positivity)
      ring

omit [Nonempty ι] in
theorem correction_norm (H : M ι) (β : ℝ) (X : M ι)
    (h : ∀ t : ℝ, |t| ≤ |β| → ‖imaginary H t X‖ ≤ D) :
    ‖correction H β X‖ ≤ |β| * D := by
  rw [correction,norm_smul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,weightedMean]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have he (a : ℝ) (ha : a ∈ Set.uIoc (0:ℝ) 1) :
      ‖firstWeight a • imaginary H (-(a*β)) X‖ ≤ D := by
    rw [Set.uIoc_of_le zero_le_one] at ha
    rw [norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _)
      (UnitWeight.first.bound _ ⟨ha.1.le,ha.2⟩)).trans (h _ ?_)
    rw [abs_neg,abs_mul,abs_of_nonneg ha.1.le]
    exact mul_le_of_le_one_left (abs_nonneg _) ha.2
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const he

theorem correction_thermal (hk : Kᴴ = K)
    (h : ∀ t : ℝ, |t| ≤ |β| → thermalNorm K β (imaginary H t X) ≤ D) :
    thermalNorm K β (correction H β X) ≤ |β| * D := by
  have hz := Real.sqrt_pos.mpr (partition_pos K β hk)
  rw [correction,thermalNorm_smul _ _ _ hk,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [thermalNorm_rep _ _ _ hk,UnitWeight.first.map,div_le_iff₀ hz]
  have he (a : ℝ) (ha : a ∈ Set.uIoc (0:ℝ) 1) :
      ‖firstWeight a • Weighted.rep K β (imaginary H (-(a*β)) X)‖ ≤
        D * Real.sqrt (partition K β).re := by
    rw [Set.uIoc_of_le zero_le_one] at ha
    have ht : |-(a*β)| ≤ |β| := by
      rw [abs_neg,abs_mul,abs_of_nonneg ha.1.le]
      exact mul_le_of_le_one_left (abs_nonneg _) ha.2
    rw [norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _)
      (UnitWeight.first.bound _ ⟨ha.1.le,ha.2⟩)).trans ?_
    have hu := h _ ht
    rwa [thermalNorm_rep _ _ _ hk,div_le_iff₀ hz] at hu
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const he

end FiniteRow
end Kpz.ThermalTransport

