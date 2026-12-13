module

public import Squeezing.GraphEnergyRadialOrderedCriteria

@[expose] public section

/-!
# Ordered states approaching the transition beyond its finite-size window
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open Conjecture Exchange CollectiveTraces QuarticThermal QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι]

open Gaussian (step step_pos step_normal step_le system charge)
open MeanField Sharp
open Layer.Thermal (Ordered)
open RotationSpectrum (Magnet Wave empirical empirical_integral normal normal_char)
open MeasureTheory ProbabilityTheory
variable {P : Mat N} {u v c m L J Jz β : ℝ} {w : Magnet N} {α : ℝ → ℝ}

open Filter
open scoped Topology
variable {n : ℕ → ℕ} {T : ∀ k, Mat (n k)} {r U W M E : ℕ → ℝ}

variable {K τ : ℝ} {H : ℕ → ℝ}

/-- Distance above the transition in units of the critical width. -/
def edgeDistance (N : ℕ) (u : ℝ) := (u-2)/step N

def edgeMargin (β Jz : ℝ) := (2-β*Jz/2)/4

structure OrderedApproach {n : ℕ → ℕ} (T : ∀ k, Mat (n k)) (r M : ℕ → ℝ)
    (J Jz β c K : ℝ) : Prop where
  sites : Tendsto n atTop atTop
  regular : ∀ᶠ k in atTop, Regular (T k) 0
  gap : ∀ᶠ k in atTop, Gap (T k) c
  bounded : ∀ᶠ k in atTop, frob (T k) ≤ K
  stiffness : 0 < c
  longitudinal : 0 ≤ Jz
  stronger : Jz < J
  inverse : 0 < β
  temperature : Tendsto r atTop (𝓝 β)
  critical : β*J = 4
  phase : ∀ᶠ k in atTop, Ordered (r k*J/2) (M k)
  distance : Tendsto (fun k => edgeDistance (n k) (r k*J/2)) atTop atTop

theorem rate_fraction (K c τ : ℝ) (hH : Tendsto H atTop atTop) :
    Tendsto (fun k => windowRate K c τ (H k) / H k) atTop (𝓝 0) := by
  have hh := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hH)).const_mul
    (orderedBudget K c τ)
  rw [mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [hH.eventually (eventually_gt_atTop 0)] with k hk
  change _ * (Real.sqrt (H k))⁻¹ = _
  rw [←div_eq_mul_inv]
  rw [windowRate,div_eq_div_iff (Real.sqrt_pos.mpr hk).ne' hk.ne',
    mul_assoc,←sq,Real.sq_sqrt hk.le]


namespace OrderedApproach
variable (h : OrderedApproach T r M J Jz β c K)
include h

theorem parameter : Tendsto (fun k => r k*J/2) atTop (𝓝 2) := by
  have hu := (h.temperature.mul_const J).div_const 2
  rwa [show β*J/2 = 2 by linarith only [h.critical]] at hu

theorem margin : 0 < edgeMargin β Jz := by
  have hh := mul_lt_mul_of_pos_left h.stronger h.inverse
  rw [edgeMargin]
  linarith only [hh,h.critical]

theorem finite :
    ∀ᶠ k in atTop, GibbsWindow (system J Jz (T k)).frame (r k) (M k) c (edgeMargin β Jz) K
      (edgeDistance (n k) (r k*J/2)) := by
  have hs := Gaussian.step_tendsto h.sites
  have hx := h.parameter.add (hs.const_mul 2)
  have hy := ((h.temperature.mul_const Jz).div_const 2).add_const (2*edgeMargin β Jz)
  have hv : β*Jz/2 + 2*edgeMargin β Jz < 2 := by
    have hh := h.margin
    unfold edgeMargin at hh ⊢
    linarith only [hh]
  filter_upwards [h.sites.eventually (eventually_ge_atTop 2),h.regular,h.gap,h.bounded,
    h.phase,h.temperature.eventually_const_lt h.inverse,h.distance.eventually (eventually_ge_atTop 1),
    hs.eventually_lt_const h.margin,hx.eventually_lt_const (by norm_num : (2:ℝ)+2*0 < 3),
    hy.eventually_lt_const hv] with k hn hr hg hb hm hi hd hs' hx' hy'
  have hp : 0 < n k := by omega
  have hz := h.longitudinal
  have hw : OrderedWindow (T k) (r k*J/2) (r k*Jz/2) (M k) c (edgeMargin β Jz) K
      (edgeDistance (n k) (r k*J/2)) :=
    ⟨hr,hg,hp,h.stiffness,hb,hm,by positivity,hy'.le,h.margin,hs'.le,hx'.le,hd,
      (div_mul_cancel₀ _ (step_pos hp).ne').symm⟩
  exact ⟨⟨hw,hn,score_eigen _ _⟩,hi,h.longitudinal,h.stronger⟩

theorem precision_limit :
    Tendsto (fun k => windowPrecision K c (edgeMargin β Jz)
      (edgeDistance (n k) (r k*J/2)) (r k*J/2)) atTop (𝓝 0) := by
  have he := (h.parameter.pow 3).mul (rate_fraction K c (edgeMargin β Jz) h.distance)
  rw [mul_zero] at he
  exact he

theorem charge_limit :
    Gaussian.Limit (fun k => system J Jz (T k)) r β (β*(J-Jz)) := by
  have ha := mul_pos h.inverse (sub_pos.mpr h.stronger)
  have hA := h.temperature.mul_const (J-Jz)
  have hK : Tendsto (fun k => windowPrice J Jz (r k) c) atTop (𝓝 (windowPrice J Jz β c)) :=
    ((windowPrice_continuous J Jz c).tendsto β).comp h.temperature
  have he := h.precision_limit
  refine Gaussian.estimates_limit ?_ ha h.temperature hA hK he
  have ht := ((Gaussian.price_tendsto 1 hK).const_mul 2).mul he
  rw [mul_zero] at ht
  filter_upwards [h.finite,he.eventually_lt_const zero_lt_one,ht.eventually_lt hA ha]
    with k hk he' hs'
  exact hk.charge_estimates he'.le hs'.le

theorem frob_limit : Tendsto (fun k => frob (T k) / Real.sqrt (n k)) atTop (𝓝 0) := by
  have hh := (Gaussian.step_tendsto h.sites).const_mul K
  rw [mul_zero] at hh
  refine squeeze_zero' (Eventually.of_forall fun k =>
    div_nonneg (frob_nonneg _) (Real.sqrt_nonneg _)) ?_ hh
  filter_upwards [h.bounded] with k hk
  rw [step,←div_eq_mul_inv]
  exact div_le_div_of_nonneg_right hk (Real.sqrt_nonneg _)

end OrderedApproach

end Squeezing.GraphEnergy.Radial
