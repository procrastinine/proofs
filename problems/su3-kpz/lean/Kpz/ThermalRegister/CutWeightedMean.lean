import Kpz.ThermalRegister.CutImagAverage

/-!
# Weighted averages and their local approximations

The constant weight produces the averaged current. The first moment,
with weight 1 − a, will give a primitive of its difference from the
original current under the generator of time translations.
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

open MeasureTheory
open scoped Interval

structure UnitWeight (w : ℝ → ℂ) : Prop where
  continuous : Continuous w
  bound : ∀ a ∈ Set.Icc (0:ℝ) 1, ‖w a‖ ≤ 1

lemma UnitWeight.one : UnitWeight (fun _ => 1) := ⟨continuous_const,fun _ _ => norm_one.le⟩

def firstWeight (a : ℝ) : ℂ := 1-a

lemma UnitWeight.first : UnitWeight firstWeight := by
  refine ⟨continuous_const.sub Complex.continuous_ofReal,fun a ha => ?_⟩
  rw [firstWeight,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr ha.2)]
  exact sub_le_self _ ha.1

def weightedMean (w : ℝ → ℂ) (H : Matrix α α ℂ) (β : ℝ) (X : Matrix α α ℂ) :=
  ∫ a in (0:ℝ)..1, w a • imaginary H (-(a*β)) X

lemma weightedMean_one (H : Matrix α α ℂ) (β : ℝ) (X : Matrix α α ℂ) :
    weightedMean (fun _ => 1) H β X = imagAverage H β X := by
  simp [weightedMean,imagAverage_apply]

variable {w : ℝ → ℂ}

lemma UnitWeight.integrable (hw : UnitWeight w)
    (H : Matrix α α ℂ) (β : ℝ) (X : Matrix α α ℂ) :
    IntervalIntegrable (fun a => w a • imaginary H (-(a*β)) X) volume 0 1 :=
  (hw.continuous.smul (imag_continuous H β X)).intervalIntegrable ..

lemma UnitWeight.map (hw : UnitWeight w)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : Matrix α α ℂ →ₗ[ℂ] E) (H : Matrix α α ℂ) (β : ℝ) (X : Matrix α α ℂ) :
    f (weightedMean w H β X) = ∫ a in (0:ℝ)..1, w a • f (imaginary H (-(a*β)) X) := by
  have he := (f.toContinuousLinearMap.intervalIntegral_comp_comm (hw.integrable H β X)).symm
  simp only [map_smul] at he
  exact he

lemma UnitWeight.hom (hw : UnitWeight w)
    (f : Matrix α α ℂ →ₐ[ℂ] Matrix γ γ ℂ) (H : Matrix α α ℂ) (β : ℝ) (X : Matrix α α ℂ) :
    f (weightedMean w H β X) = weightedMean w (f H) β (f X) := by
  change f.toLinearMap (weightedMean _ _ _ _) = _
  rw [hw.map,weightedMean]
  exact intervalIntegral.integral_congr fun t _ => congrArg (_ • ·) (imaginary_hom _ _ f _)

lemma UnitWeight.difference (hw : UnitWeight w)
    (H F : Matrix α α ℂ) (β : ℝ) (X : Matrix α α ℂ) {D : ℝ}
    (h : ∀ t : ℝ, |t| ≤ |β| → ‖imaginary H t X - imaginary F t X‖ ≤ D) :
    ‖weightedMean w H β X - weightedMean w F β X‖ ≤ D := by
  rw [weightedMean,weightedMean,← intervalIntegral.integral_sub
    (hw.integrable H β X) (hw.integrable F β X)]
  have hh (a : ℝ) (ha : a ∈ Set.uIoc (0:ℝ) 1) :
      ‖w a • imaginary H (-(a*β)) X - w a • imaginary F (-(a*β)) X‖ ≤ D := by
    rw [Set.uIoc_of_le zero_le_one] at ha
    rw [← smul_sub,norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hw.bound _ ⟨ha.1.le,ha.2⟩)).trans (h _ ?_)
    rw [abs_neg,abs_mul,abs_of_nonneg ha.1.le]
    exact mul_le_of_le_one_left (abs_nonneg _) ha.2
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hh

end Auxiliary
end Kpz.ThermalTransport
