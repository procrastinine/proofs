module

public import Squeezing.GraphEnergyRadialPressure
public import Squeezing.WeightedGibbs

@[expose] public section

/-!
# Thermal second moments of the centered exchange along one axis
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open Conjecture Exchange CollectiveTraces QuarticThermal QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι]

open MeanField Sharp
open WeightedTorque (bound_single bounds_pair prefactor logZ_bounds mismatch_thermal)
open HybridGibbs Mixed MixedNoise Velocity.Pointer ProductEnergy GraphDynamics
open Layer.Thermal (pressure Ordered)
variable {P : Mat N} {A : Single} {u v c m J Jz β t : ℝ}

theorem axis_cap (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hu : 0 < u) (hv : 0 ≤ v) (hj : v ≤ u) (hm : Phase u m) (ha : Axis A)
    (ht : |t| ≤ width u c) :
    Capped (coupling P u v + (t:ℂ) • component A (P-uniform N))
      (N*pressure u m + price u c * rate P) := by
  have h₀ : |(0:ℝ)| ≤ width u c := by rw [abs_zero]; exact (width_pos hu hc).le
  rcases ha with rfl|rfl|rfl
  · simpa only [V,component_scale,Complex.ofReal_zero,zero_scale_op,add_zero] using three_cap h hg hn hc hu hv hj hm ht h₀ h₀
  · simpa only [V,component_scale,Complex.ofReal_zero,zero_scale_op,add_zero,zero_add]
      using three_cap h hg hn hc hu hv hj hm h₀ ht h₀
  simpa only [V,component_scale,Complex.ofReal_zero,zero_scale_op,zero_add] using three_cap h hg hn hc hu hv hj hm h₀ h₀ ht

theorem equal_cross (P : Mat N) (A : Single) :
    Sharp.cross A A P = component A P := by
  rw [Sharp.cross]
  change ((1/2:ℝ):ℂ) • (component A P + component A P) = _
  push_cast
  module

theorem scaled_axis_cap (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β) (hm : Phase (β*J/2) m) (ha : Axis A)
    (ht : |t| ≤ strength J Jz β c) :
    Capped (((-β:ℝ):ℂ) • xxz 0 J Jz P + (t:ℂ) • (((J-Jz:ℝ):ℂ) • component A (P-uniform N)))
      (N*pressure (β*J/2) m + Sharp.limit J Jz β c * rate P) := by
  rw [smul_smul,←Complex.ofReal_mul,←MeanField.score_eq]
  have hh := axis_cap h hg hn hc hm.positive (show 0 ≤ β*Jz/2 by positivity)
    (by gcongr) hm ha (strength_le hj ht).2
  intro σ d
  refine (hh σ d).trans ?_
  rw [Sharp.limit,price]
  linarith only [rate_one hn P]

def rmsCost (J Jz β c : ℝ) := prefactor J Jz β c (Sharp.limit J Jz β c) / (J-Jz)

theorem axis_rms (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β) (hm : Phase (β*J/2) m) (ha : Axis A) :
    rms (base (xxz 0 J Jz P) β) (component A (P-uniform N)) ≤ rmsCost J Jz β c * rate P := by
  have hb := bounds_pair hn h ha ha J Jz β (J-Jz) rfl
  dsimp only at hb
  rw [equal_cross] at hb
  have he := logZ_bounds h hg hc hz hj hβ hm hn
  have hd := gibbsFrame (ferro_symm J Jz P) β
  have ht : (component A (P-uniform N)).toLinearMap.IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (component_star ha _)
  have hh := bound_single h hc hj hm hβ le_rfl (rate_one hn P) hd
    (Sharp.limit_pos Jz c hm.positive).le (by
      rw [mismatch_thermal (ferro_symm _ _ _),abs_of_nonpos (sub_nonpos.mpr he.1)]
      linarith only [he.2]) (fun _ h' => Sharp.capped_fields h hg hc hz hj hβ hm hn h')
    (scalar_symmetric ht (J-Jz)) hb (fun _ h' => scaled_axis_cap h hg hn hc hz hj hβ hm ha h')
  rw [ProductEnergy.rms,Ward.prepared_smul hd.positive,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr hj)] at hh
  rw [rmsCost,div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hj),mul_comm]
  exact hh


end Squeezing.GraphEnergy.Radial
