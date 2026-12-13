module

public import Squeezing.DisorderedDensity
public import Squeezing.DisorderedReadout

@[expose] public section

/-!
# Scalable squeezing without equilibrium planar order

The exchange constants, axial potential, and inverse temperature are
fixed throughout this family. The energy densities of the polarized
product and of the Gibbs state agree in the limit. Alternatively each
finite volume admits exact matching in the same compact interval of
temperatures. Both thermal spin moments are linear at either choice.
-/

noncomputable section
namespace Squeezing.Disordered

open ChainOperators HybridGibbs Conjecture GuardHilbert QuarticThermal Filter
open scoped Topology

variable {β : ℝ}

theorem density_limit (hβ : β ∈ Set.Icc (0:ℝ) 1) (hs : deriv cellZ β = 0) :
    Tendsto (fun k => (expval (family.H k) (plusX (family.sites k)) -
      gibbs (family.H k) (family.H k) β)/(family.sites k:ℝ)) atTop (𝓝 0) := by
  have hn : Tendsto (fun k => (family.sites k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp family.growing
  have ht : Tendsto (fun k => (curvature β+3) * (Real.sqrt (family.sites k))⁻¹)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using!
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hn)).const_mul (curvature β+3)
  apply (tendsto_zero_iff_abs_tendsto_zero _).2
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ ht
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with k hk
  rw [Function.comp_apply,abs_div,abs_of_pos hk,div_le_iff₀ hk]
  have he : (curvature β+3)*(Real.sqrt (family.sites k))⁻¹*(family.sites k:ℝ) =
      (curvature β+3)*Real.sqrt (family.sites k) := by
    rw [mul_assoc]
    congr 1
    rw [inv_mul_eq_div,div_eq_iff (Real.sqrt_pos_of_pos hk).ne',←sq,Real.sq_sqrt hk.le]
  rw [he]
  exact matching_error (n:=k+32) (by omega) hβ hs

/-- This witness uses the late readout, with the same time and power as
in the finite-volume optimality theorem. -/
theorem scalable (hβ : β ∈ Set.Icc (0:ℝ) 1) (hs : deriv cellZ β = 0) :
    scalableQuench family β := by
  refine ⟨fun k => plusX (family.sites k),fun k => QuarticReadout.time (family.sites k),
    10^6,1,4/5,6/5,by norm_num,zero_lt_one,by norm_num,by norm_num,
    fun k => ⟨ChainPhase.plusX_product _,plusX_norm _⟩,density_limit hβ hs,?_⟩
  filter_upwards [optimal] with k hk
  exact ⟨le_trans (by positivity) hk.1,by rw [one_mul]; exact hk.2.1,hk.2.2.2.1⟩

theorem fixed_temperature :
    ∃ β ∈ Set.Ioo (1/64:ℝ) 1, deriv cellZ β = 0 ∧
      chargeInvariant family ∧ (∀ k, Order 4 (family.H k)) ∧
      (∀ k, gibbs (family.H k) (planar (family.sites k)) β ≤ 4*(family.sites k:ℝ)/3 ∧
        gibbs (family.H k) ((jz (family.sites k))^2) β ≤ 2*(family.sites k:ℝ)/3) ∧
      ¬ ordered family β ∧ scalableQuench family β ∧ cubicReadout family ∧
      (∀ᶠ k in atTop, QuarticReadout.optimal (family.H k)) ∧
      ∀ k, ∃ γ ∈ Set.Icc (1/64:ℝ) 1, Matched (family.H k) γ := by
  obtain ⟨β,hβ,hs⟩ := stationary
  have hu : β ∈ Set.Icc (0:ℝ) 1 :=
    ⟨le_trans (by norm_num : (0:ℝ) ≤ 1/64) hβ.1.le,hβ.2.le⟩
  exact ⟨β,hβ,hs,invariant,finite_order,linear_spin hu,no_order hu,scalable hu hs,
    readout,optimal,Disordered.exact⟩

end Squeezing.Disordered
