module

public import Kpz.Profile.WaveCyclicAction
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Recovering an exponential from small time increments

An L² derivative at time zero gives a pointwise limit along a
subsequence of time steps. The scalar limit for the corresponding
powers follows from differentiability of the logarithm at one.
-/
@[expose] public section

noncomputable section

open Filter Topology Set MeasureTheory WeakDual
open scoped ComplexConjugate InnerProductSpace CompactlySupported ENNReal

namespace Kpz.Profile.Cut

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]


variable {ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)} {e : H}


lemma root_limit {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {z : ℕ → ℂ} {w : ℂ}
    (h : Tendsto (fun i => (m i : ℂ) * (z i - 1)) atTop (𝓝 w)) :
    Tendsto (fun i => z i ^ m i) atTop (𝓝 (Complex.exp w)) := by
  have ht : Tendsto (fun i => (m i : ℂ)⁻¹) atTop (𝓝 0) := by
    have hr := tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop
      (R := ℝ)).comp hm)
    simpa only [Function.comp_apply,Complex.ofReal_inv,Complex.ofReal_natCast,
      Complex.ofReal_zero] using hr.ofReal
  have hz : Tendsto z atTop (𝓝 1) := by
    have hs := ht.mul h
    rw [zero_mul] at hs
    refine tendsto_sub_nhds_zero_iff.mp (hs.congr' ?_)
    filter_upwards [hm.eventually (eventually_ne_atTop 0)] with i hi
    exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hi) _
  have hl := Complex.hasDerivAt_log Complex.one_mem_slitPlane
  have hg := (continuousAt_dslope_same.mpr hl.differentiableAt).tendsto.comp hz
  rw [dslope_same,hl.deriv,inv_one] at hg
  have he := h.mul hg
  rw [mul_one] at he
  refine ((Complex.continuous_exp.tendsto _).comp he).congr' ?_
  filter_upwards [hz.eventually_ne one_ne_zero] with i hi
  dsimp only [Function.comp_apply]
  have hi' := sub_smul_dslope Complex.log 1 (z i)
  rw [smul_eq_mul,Complex.log_one,sub_zero] at hi'
  rw [mul_assoc,hi',Complex.exp_nat_mul,Complex.exp_log hi]

omit [CompleteSpace H] in
lemma vector_slope {v : ℝ → H} {w : H} (h : HasDerivAt v w 0) (t : ℝ) :
    Tendsto (fun n : ℕ => (n : ℂ) • (v (t/n) - v 0)) atTop (𝓝 ((t:ℂ) • w)) := by
  have ht : Tendsto (fun n : ℕ => t / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hg := (continuousAt_dslope_same.mpr h.differentiableAt).tendsto.comp ht
  rw [dslope_same,h.deriv] at hg
  rw [Complex.coe_smul]
  refine (tendsto_const_nhds.smul hg).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  dsimp only [Function.comp_apply]
  rw [← sub_smul_dslope,sub_zero,← Complex.ofReal_natCast,Complex.coe_smul,
    smul_smul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]

end Kpz.Profile.Cut
