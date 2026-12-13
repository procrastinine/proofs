module

public import Squeezing.GraphEnergyRadialOrderedMoments

@[expose] public section

/-!
# The static input to the Gaussian fluctuation equation in the ordered layer
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open Conjecture Exchange CollectiveTraces QuarticThermal QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι]

open MeanField Sharp
open HybridGibbs Mixed MixedNoise Velocity.Pointer ProductEnergy GraphDynamics
open Layer.Thermal (pressure Ordered)
variable {P : Mat N} {A : Single} {u v c m J Jz β t : ℝ}

open Gaussian (step step_pos)
variable {C K τ W R : ℝ}

open Gaussian (step_normal step_sq step_le)
open DiffuseSpin (stability phase_size tiltCost tiltCost_pos)
variable {a b e w r z q s κ ξ D : ℝ}

variable {B : OrthonormalBasis ι ℂ (Space N)} {g : ι → ℝ}

open Gaussian (charge system)
open RotationSpectrum (Magnet)

theorem allowance_one (hu : 0 < u) (hc : 0 < c) (hj : v < u) : 1 ≤ allowance u v c := by
  have hw := width_pos hu hc
  have hp : 1 ≤ price u c := by
    unfold price Sharp.multiplier modeCost rowBound sizeFactor
    linarith only [hu,sq_nonneg u,
      show 0 ≤ (18+3*(64*(5+3*u))+(32*(1+4)+7)*(5+3*u))*
        (1+128^2*(4*(2*(u+u^2+2)))) by positivity,
      show 0 ≤ 128^2*(4*(2*(u+u^2+2)))*|Real.log (width u c)| by positivity]
  have hs := sub_pos.mpr hj
  have hx := zero_lt_one.trans_le hp
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  unfold allowance
  exact le_add_of_le_of_nonneg
    (le_add_of_le_of_nonneg ((one_le_div hw).mpr ((width_le _ _).trans hp)) (by positivity))
    (by positivity)

theorem varianceCost_nonneg (hu : 0 < u) (hc : 0 < c) (hj : v < u) : 0 ≤ varianceCost u v c := by
  have hs := Gaussian.sensitivity_pos hu hc
  have hx := zero_lt_one.trans_le (allowance_one hu hc hj)
  unfold varianceCost Gaussian.radialCost Sharp.multiplier modeCost rowBound sizeFactor localNorm
  positivity

namespace OrderedSpectrum
variable [Nonempty ι] (h : OrderedSpectrum P u v m c τ K t B g)
include h

theorem source_mean {T : Op N} (ht : T.toLinearMap.IsSymmetric) (hs : 0 < s)
    (hc : Capped (coupling P u v + (s:ℂ) • T)
      (N*pressure u m + Real.log (Real.sqrt N) + orderedPrice K c τ t)) :
    ∑ i, law g (-1) i * expval T (B i) ≤ (sourceCost K c τ * Real.sqrt t)/s := by
  have hh := diagonal_jensen (h.source_trace ht hc)
  have hn := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  rw [le_div_iff₀ hs,mul_comm _ s]
  simp only [mul_left_comm (law g (-1) _) s,←Finset.mul_sum] at hh
  linarith only [hh,hn,sourceCost_le (K:=K) (τ:=τ) (c:=c) h.distance]

theorem source_abs {T : Op N} (ht : T.toLinearMap.IsSymmetric) (hs : 0 < s)
    (hc : ∀ r : ℝ, |r| ≤ s → Capped (coupling P u v + (r:ℂ) • T)
      (N*pressure u m + Real.log (Real.sqrt N) + orderedPrice K c τ t)) :
    ∑ i, law g (-1) i * |expval T (B i)| ≤ (sourceCost K c τ * Real.sqrt t)/s := by
  have hp := h.source_trace ht (hc s (abs_of_pos hs).le)
  have hn := h.source_trace ht (hc (-s) (by rw [abs_neg,abs_of_pos hs]))
  have hx (x z : ℝ) :
      Real.exp (x+s*|z|) ≤ Real.exp (x+s*z)+Real.exp (x+ -s*z) := by
    rcases le_total 0 z with hz|hz
    · rw [abs_of_nonneg hz]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    rw [abs_of_nonpos hz,mul_neg,neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le
  have he := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hx (g i) (expval T (B i))
  rw [Finset.sum_add_distrib] at he
  have hh := diagonal_jensen (K:=orderedLoss K c τ t+Real.log 2)
    ((he.trans (add_le_add hp hn)).trans_eq (by
      rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)]
      ring))
  rw [le_div_iff₀ hs,mul_comm _ s]
  simp only [mul_left_comm (law g (-1) _) s,←Finset.mul_sum] at hh
  linarith only [hh,sourceCost_le (K:=K) (τ:=τ) (c:=c) h.distance]

omit [Nonempty ι] in
theorem axial_cap :
    Capped (coupling P u v + (τ:ℂ) • component Z (uniform N))
      (N*pressure u m + Real.log (Real.sqrt N) + orderedPrice K c τ t) := by
  have h₀ : |(0:ℝ)| ≤ width 2 c := by
    rw [abs_zero]; exact (width_pos (by norm_num) h.stiffness).le
  simpa only [Complex.ofReal_zero,zero_scale_op,add_zero] using
    h.equilibrium_sources h.margin.le le_rfl (Or.inl rfl : X = X ∨ X = Y) h₀ h₀

theorem field_loss :
    ∑ i, law g (-1) i * energyLoss P (B i) ≤ fieldCost K c τ * Real.sqrt t := by
  have hw := width_pos (by norm_num : (0:ℝ)<2) h.stiffness
  have h₀ : |(0:ℝ)| ≤ width 2 c := by rw [abs_zero]; exact hw.le
  have hs := h.source_mean (V_symmetric _ _ _) hw (by
    simpa only [Sharp.fields,Complex.ofReal_zero,zero_scale_op,add_zero] using
      h.equilibrium_sources le_rfl h.margin.le (Or.inl rfl : X = X ∨ X = Y)
        (abs_of_pos hw).le h₀)
  have hq := h.source_mean (z_symm _) h.margin h.axial_cap
  have hz := h.source_abs (z_symm (P-uniform N)) hw (by
    intro s hs
    rw [←z_source]
    exact h.centered h₀ h₀ hs)
  have hx := h.source_abs (xy_symm (P-uniform N)) hw (by
    intro s hs
    rw [←xy_source]
    exact h.centered hs hs h₀)
  simp only [energyLoss,mul_add,Finset.sum_add_distrib]
  refine (add_le_add (add_le_add (add_le_add hs hq) hx) hz).trans ?_
  have hh := mul_nonneg (sourceCost_pos K c τ).le (Real.sqrt_nonneg t)
  rw [fieldCost]
  simp only [div_eq_mul_inv]
  linarith only [hh]

theorem normal :
    NormalEstimate P u v m c B g (orderedBudget K c τ * Real.sqrt t) := by
  have hs := h.budget.1
  have hu := h.phase.positive
  have hr := zero_le_one.trans h.budget_one
  refine ⟨⟨h.regular,h.size,hu,h.nonneg,h.easy,h.eigen,hs,?_⟩,h.phase,?_⟩
  · exact h.field_loss.trans ((mul_le_mul_of_nonneg_right h.budget.2.1
      (Real.sqrt_nonneg _)).trans (le_mul_of_one_le_left hr (allowance_one hu h.stiffness h.easy)))
  have he := (h.energy_moment 2).trans (mul_le_mul_of_nonneg_right h.budget.2.2.1
    (Real.sqrt_nonneg _))
  simp only [sq_abs] at he
  simp only [mul_add,mul_one,Finset.sum_add_distrib,sum_law]
  have hp := mul_le_mul_of_nonneg_right (allowance_one hu h.stiffness h.easy) hr
  have hm := Gaussian.sensitivity_pos hu h.stiffness
  have hc : 0 ≤ Gaussian.radialCost u v c := by
    unfold Gaussian.radialCost Sharp.multiplier modeCost rowBound sizeFactor localNorm
    positivity
  rw [varianceCost]
  linarith only [he,hp,h.budget_one,mul_nonneg hc hr]


end OrderedSpectrum

end Squeezing.GraphEnergy.Radial
