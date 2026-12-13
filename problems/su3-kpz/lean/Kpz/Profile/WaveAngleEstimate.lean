import Kpz.Profile.WaveAnglePath
import Kpz.Profile.WaveAngleIntegral

/-!
# Lifting the angular estimate to the strip boundary

For the derivative of the sine defect the nonnegative weight can be
kept inside the harmonic gradient estimate. Choosing the tangent point
in the logarithm at the final height gives a uniform numerator and a
simple pole in the integration variable.
-/

noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Kpz.LaxFamily Scatter Scatter.RectangleModule

variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ}


namespace JointRows
namespace Continuation

variable {J : JointRows hS q Q κ} (A : J.Continuation)


variable [IsMarkovKernel κ] {k B K T t : ℝ} {i : RowIndex d}

attribute [local irreducible] stripPhase pathDerivative variation

lemma variation_bound (he : A.RowEnergy k i B) (hB : 0 ≤ B)
    (u : ℝ) (ht : 0 ≤ t) (ht' : t < 1) {L : ℝ} (hL : 1 ≤ L)
    (hk : ∫ w, A.penalty (k,w) i u t ∂κ k ≤ K) :
    let s := (i.2:ℝ)+1
    Integrable (fun w => |A.variation (k,w) i u t|) (κ k) ∧
    ∫ w, |A.variation (k,w) i u t| ∂κ k ≤
      (2/Angle.radius t) * ((log L + 2)*K + (2/L)*(8*B*(s+|u|)^2/(1-t))) := by
  intro s
  let p := fun w => A.penalty (k,w) i u t
  let f := fun w => A.θ (k,w) i
  let z := upperPoint u t
  have hz : z.re = u := by simp [z,upperPoint,Complex.mul_re]
  have hz' : |z.im| ≤ t/2 := by
    simp only [z,upperPoint,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,
      Complex.I_im,zero_mul,one_mul,zero_add]
    rw [show ((t:ℂ)/2).re = t/2 by simp]
    exact (abs_of_nonneg (by positivity : 0 ≤ t/2)).le
  have hp : Measurable p := measurable_const.sub
    (((A.measurable_H i u t).comp measurable_prodMk_left).cos)
  have h (v : ℂ) (hr : v.re = u) (hi : |v.im| ≤ t/2) :
      Integrable (fun w => p w * ‖deriv (f w) v‖) (κ k) ∧
      ∫ w, p w * ‖deriv (f w) v‖ ∂κ k ≤
        (2/Angle.radius t) * ((log L + 2)*K + (2/L)*(8*B*(s+|u|)^2/(1-t))) := by
    have h₁ := Angle.weighted_derivative (f := fun w => A.F (k,w) i)
      (fun w => A.phase i (k,w)) (A.measurable_fibre k i) he (by simp) hB hi ht' hL hp
      (fun _ => A.penalty_nonneg _ _ _ _) (fun _ => A.penalty_le _ _ _ _) hk
    rw [hr] at h₁
    exact h₁
  obtain ⟨h₁,h₂⟩ := h z hz hz'
  obtain ⟨h₃,h₄⟩ := h (conj z) (by rw [Complex.conj_re,hz])
    (by rw [Complex.conj_im,abs_neg]; exact hz')
  have hb (w) : |A.variation (k,w) i u t| ≤
      (p w * ‖deriv (f w) z‖ + p w * ‖deriv (f w) (conj z)‖)/2 := by
    rw [variation,abs_mul,abs_of_nonneg (A.penalty_nonneg _ _ _ _),← mul_add,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (A.speed_bound (k,w) i u ((abs_of_nonneg ht).trans_lt ht')) (A.penalty_nonneg _ _ _ _)
  have hi := (h₁.add h₃).div_const 2
  have hh : Integrable (fun w => |A.variation (k,w) i u t|) (κ k) := by
    have hm₀ : Measurable (fun w : Ω => (w,t)) := measurable_prodMk_right
    have hm : Measurable (fun w => A.variation (k,w) i u t) :=
      (A.measurable_variation k i u).comp hm₀
    refine hi.mono' (continuous_abs.measurable.comp hm).aestronglyMeasurable
      (.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact hb w
  refine ⟨hh,(integral_mono hh hi hb).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_div,integral_add h₁ h₃]
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by linarith)

end Continuation
end JointRows
end Kpz.Profile.Cut
