module

public import Kpz.Profile.WaveSquareSampleMean

/-!
# Identities of the actual random projection

Averaging the two infinitesimal increments cancels all terms from
the centres of the two disks. After subtracting the deterministic
kernel the Hilbert–Schmidt fluctuation has mean zero.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Square

open Schur

lemma Disk.PolynomialMoments.linear {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {μ : Measure Ω} {f : Ω → E} (h : Disk.PolynomialMoments μ f) (T : E →L[ℂ] F) :
    Disk.PolynomialMoments μ (fun x => T (f x)) := by
  have hm : AEStronglyMeasurable (fun x => T (f x)) μ :=
    T.continuous.comp_aestronglyMeasurable h.measurable
  refine ⟨hm,fun k => ((h.powers k).const_mul (‖T‖^k)).mono' (hm.norm.pow k) ?_⟩
  filter_upwards with x
  change ‖‖T (f x)‖^k‖ ≤ ‖T‖^k * ‖f x‖^k
  rw [Real.norm_of_nonneg (by positivity),← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) _

namespace Circle

open Disk Square.Cauchy

variable {n : ℕ} [NeZero n] {μ : Measure (Table n)} [IsProbabilityMeasure μ]
  {K₀ : Op Space}

omit [NeZero n] in
lemma rotor_flow_integrable (h : Local μ) (hf : ∀ᵐ A ∂μ, A.Factorization)
    (Z : Op Space) :
    Integrable (fun A => flow Z (reflect (av (rotor K₀ A)))) μ := by
  have hp := (rotor_moments h hf K₀).linear av
  have hr : PolynomialMoments μ (fun A => reflect (av (rotor K₀ A))) :=
    (hp.linear ((2:ℂ) • ContinuousLinearMap.id ℂ (Op Space))).sub (.constant μ 1)
  have hi (W : Op Space) : Integrable
      (fun A => bracket (reflect (av (rotor K₀ A)) * W * reflect (av (rotor K₀ A))) W) μ :=
    bracket_integrable (((hr.mul (.constant μ W)).mul hr).integrable) W
  exact ((hi Z).sub' (hi (star Z))).smul (1/2:ℝ)

variable (hk : ∀ i : ℤ, K₀ (basis i) = if 0 ≤ i then basis i else -(basis i))
  (h : Local μ) (hf : ∀ᵐ A ∂μ, A.Factorization)
  (ht : Twists (rotor K₀) μ) {B : Op Space} {c : Kernels}

include hk in
lemma centered_rotor {A : Table n} (hA : A.Factorization) (c : Kernels) :
    K₀ + ideal.op (Kernels.lift c) + ideal.op (residual c A) =
      reflect (av (rotor K₀ A)) := by
  rw [sample_operator hk hA,residual,map_sub,map_sub,← Kernels.to_operator]
  abel

include hk h hf ht

theorem sample_involution (c : Kernels) :
    (∫ A, (K₀ + ideal.op (Kernels.lift c) + ideal.op (residual c A)) *
      (K₀ + ideal.op (Kernels.lift c) + ideal.op (residual c A)) ∂μ) = 1 := by
  rw [← ht.involution (rotor_moments h hf K₀).ward]
  apply integral_congr_ae
  filter_upwards [hf] with A hA
  rw [centered_rotor hk hA]

theorem sample_drift (a b : ℂ) (Z : Op Space) :
    let c := Circle.correction (h.analytic hf 1)
    (∫ A, combined n a b Z (av (rotor K₀ A)) ∂μ) =
      (∫ A, flow Z (K₀ + ideal.op (Kernels.lift c) + ideal.op (residual c A)) ∂μ) +
        Square.correction (K₀ + ideal.op (Kernels.lift c)) Z n := by
  dsimp only
  refine (ht.balance_average (rotor_moments h hf K₀).ward a b Z
    (rotor_flow_integrable h hf Z)).trans ?_
  refine congrArg₂ (· + ·) ?_ (congrArg (fun D => Square.correction D Z n) (rotor_mean h hf hk))
  apply integral_congr_ae
  filter_upwards [hf] with A hA
  exact congrArg (flow Z) (centered_rotor hk hA _).symm

end Circle

end Kpz.Profile.UniformColour.Certificate.Square
