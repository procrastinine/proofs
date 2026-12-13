module

public import Quench.Bethe.Isotropic
public import Quench.Rapidities.Four
public import Quench.Bethe.DressedSlope

/-!
# The absolute bulk constant of the four-state chain
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Bethe

open MeasureTheory Set Real
open scoped ComplexConjugate


namespace Four

private theorem fermi_integral :
    (∫ t : ℝ in Ioi 0, exp (-π*t) * density t) = log 2/(2*π) := by
  let f (t : ℝ) := -log (1+exp (-(2*π*t)))/(2*π)
  have hd (t : ℝ) : HasDerivAt f (exp (-π*t) * density t) t := by
    have h := (((((hasDerivAt_id' t).const_mul (2*π)).neg.exp).const_add 1).log
      (by positivity)).neg.div_const (2*π)
    convert h using 1
    simp only [Pi.neg_apply]
    rw [density,cosh_eq,neg_mul,show -(2*π*t) = -(π*t)+ -(π*t) by ring,exp_add,exp_neg]
    have hp := exp_pos (π*t)
    field_simp
  have ht : Tendsto f atTop (𝓝 0) := by
    have hi : Tendsto (fun t : ℝ => 1 + exp (-(2*π*t))) atTop (𝓝 1) := by
      simpa only [Function.comp_def,add_zero,id, mul_comm _ (2*π)] using
        (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const'
          (show 0 < 2*π by positivity))).const_add 1
    simpa [f] using ((hi.log one_ne_zero).neg.div_const (2*π))
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ => hd x)
    (fun x _ => mul_nonneg (exp_pos _).le (density_pos _).le) ht]
  simp [f,one_add_one_eq_two, neg_div]

theorem isotropic_integral :
    (∫ x, rational (1/2) x * density x) = log 2/π := by
  have hr := rational_pair (a := 1/2) (by norm_num)
  have hh := hr.product density_pair 0
  simp only [zero_sub, rational_even _ _,mul_zero,cos_zero,one_mul] at hh
  rw [hh]
  have hi : Integrable (fun t => exponentialDual (1/2) t * density t) :=
    hr.dual.mul_bdd density_continuous.aestronglyMeasurable (.of_forall density_norm)
  have he : Function.Even (fun t => exponentialDual (1/2) t * density t) :=
    fun t => by simp [exponentialDual]
  rw [even_integral hi he,two_smul]
  have ht : (∫ t in Ioi 0, exponentialDual (1/2) t * density t) = log 2/(2*π) := by
    rw [← fermi_integral]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simp only [exponentialDual,abs_of_pos (mem_Ioi.mp ht)]
    ring_nf
  rw [ht]
  ring

theorem exact_bulk : bulk (rational (1/2)) 2 1 = 2-8*log 2 := by
  rw [bulk,isotropic_integral]
  field_simp
  ring

end Four

end Quench.Bethe
end
