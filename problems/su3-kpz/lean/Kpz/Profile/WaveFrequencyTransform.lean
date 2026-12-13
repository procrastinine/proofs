import Kpz.Profile.WaveFrequencyDifference
import Kpz.Profile.WaveFrequencyKernel
import Kpz.Transport.MomentsHigh

/-!
# Fractional current moments from higher differences

The zero atom of the current measure vanishes. After dilation, each
higher difference kernel therefore recovers a current moment, with
the exponent reduced by two through the Ward factor. Positivity
allows integration in either order.
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Kpz.Profile

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ ν : ProbabilityMeasure ℝ}

namespace Frequency

variable {n : ℕ} {p w : ℝ}

lemma differenceKernel_eq (hw : w ≠ 0) (n : ℕ) (t : ℝ) :
    differenceKernel n 1 t w = cosinePower n (w*t)/w^2 := by
  rw [differenceKernel,one_mul,kernT,ite_eq_right hw,cosinePower,pow_succ]
  ring

lemma differenceKernel_formula (hp : 0 < p) (hn : p < 2*((n:ℝ)+1)) (hw : w ≠ 0) :
    IntegrableOn (fun t => differenceKernel n 1 t w * weight p t) (Ioi 0) ∧
    (∫ t in Ioi 0, differenceKernel n 1 t w * weight p t) =
      |w|^(p-2) * cosineIntegral n p := by
  obtain ⟨hi,he⟩ := cosinePower_scaled hp hn hw
  simp_rw [differenceKernel_eq hw,div_mul_eq_mul_div₀]
  refine ⟨hi.div_const _,?_⟩
  rw [integral_div,he,Real.rpow_sub (abs_pos.mpr hw),Real.rpow_two,sq_abs,div_mul_eq_mul_div₀]

theorem differenceSignal_formula (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0)
    (ht : trace q = 0) (hp : 4/3 < p) (hn : p < 2*((n:ℝ)+1)) (k : ℝ) :
    IntegrableOn (fun t => differenceSignal q k n 1 t * weight p t) (Ioi 0) ∧
    (∫ t in Ioi 0, differenceSignal q k n 1 t * weight p t) =
      (∫ w, |w|^(p-2) ∂Ik q k) * cosineIntegral n p := by
  obtain ⟨_,hb⟩ := current_power_bound hd (by linarith : -(2/3:ℝ) < p-2)
  have hm := (hb q hH h0 ht k).1
  have hw := current_ae_ne_zero hd hH h0 ht k
  let f := fun w t => differenceKernel n 1 t w * weight p t
  let σ := volume.restrict (Ioi (0:ℝ))
  have hn' (w t : ℝ) : 0 ≤ f w t :=
    mul_nonneg (differenceKernel_nonneg _ _ _ _) (weight_nonneg _ _)
  have hf : Measurable (Function.uncurry f) := by
    have hω : Measurable (fun z : ℝ × ℝ => weight p z.2) := by unfold weight; fun_prop
    exact ((differenceKernel_measurable n 1).comp measurable_swap).mul hω
  have he := fun {x : ℝ} (hx : x ≠ 0) => differenceKernel_formula (by linarith : 0 < p) hn hx
  have hi : Integrable (Function.uncurry f) ((Ik q k).prod σ) := by
    apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
    refine ⟨hw.mono fun _ hx => (he hx).1,(hm.mul_const (cosineIntegral n p)).congr ?_⟩
    filter_upwards [hw] with x hx
    simp only [Function.uncurry,Real.norm_of_nonneg (hn' _ _)]
    exact (he hx).2.symm
  have h₀ (t : ℝ) : (∫ w, f w t ∂Ik q k) = differenceSignal q k n 1 t * weight p t := by
    rw [differenceSignal,←integral_mul_const]
  refine ⟨hi.integral_prod_right.congr (.of_forall h₀),?_⟩
  change (∫ t, differenceSignal q k n 1 t * weight p t ∂σ) = _
  simp_rw [←h₀]
  rw [←integral_integral_swap hi,←integral_mul_const]
  exact integral_congr_ae (hw.mono fun _ hx => (he hx).2)

end Frequency
end Kpz.Profile
