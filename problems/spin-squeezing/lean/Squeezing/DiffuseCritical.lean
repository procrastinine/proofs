module

public import Squeezing.DiffuseWindow

@[expose] public section

/-!
# Squeezing without equilibrium order when contrast is allowed to vanish
-/

noncomputable section
namespace Squeezing.DiffuseSpin
open Filter ChainOperators Exchange Mixed
open scoped Topology InnerProductSpace

variable {N : ℕ} {p : ℝ}

open GraphEnergy SpinTraces HybridCasimir OAT TowerIdentity Velocity GuardHilbert Conjecture
open Ward hiding ad
variable {H A : Op N} {k : ℕ} {J R t : ℝ}
open MixedNoise GraphEnergy.Thermal
variable {B : Op N}
variable {n : ℕ → ℕ} {ρ : ∀ i, Op (n i)} {r s e : ℕ → ℝ}
open GraphDynamics GraphEnergy.MeanField
variable {P : ∀ i, Mat (n i)} {c Jz β : ℝ}

theorem hot_match (g : Diffuse P c) (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J)
    (ht : β*J ≤ 4) : Matched P J Jz β r ↔ Tendsto r atTop (𝓝 0) := by
  refine ⟨g.high_temperature hβ hz hj ht,fun h => ?_⟩
  have hm : Phase (β*J/2) 0 := Or.inr
    ⟨half_pos (mul_pos hβ (hz.trans_lt hj)),by linarith only [ht],rfl⟩
  have hh := (((h.pow 2).const_mul (-J)).div_const 8).sub (g.energy hm hβ hz hj.le)
  norm_num at hh
  apply hh.congr'
  filter_upwards [g.regular,g.sizes.eventually (eventually_gt_atTop 0)] with i hi hn
  rw [product_energy hi,sub_div]
  field_simp

def faint (t : ℝ) := (Real.sqrt (Real.sqrt t))⁻¹

theorem faint_law {t : ℕ → ℝ} (h : Tendsto t atTop atTop) :
    Tendsto (fun i => faint (t i)) atTop (𝓝 0) ∧
    Tendsto (fun i => t i * faint (t i)^2) atTop atTop := by
  have hh := Real.tendsto_sqrt_atTop.comp h
  refine ⟨(Real.tendsto_sqrt_atTop.comp hh).inv_tendsto_atTop,hh.congr' ?_⟩
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with i hi
  rw [Function.comp_apply,faint,inv_pow,Real.sq_sqrt (Real.sqrt_nonneg _),←div_eq_mul_inv,
    eq_div_iff (by positivity : Real.sqrt (t i) ≠ 0),←sq,Real.sq_sqrt hi.le]

theorem hot_gain (g : Diffuse P c) (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J)
    (ht : β*J ≤ 4) :
    let t := fun i => sampleTime (P i) J Jz
    let p := fun i => faint (t i)
    let H := fun i => xxz 0 J Jz (P i)
    (∀ᶠ i in atTop, 0 < p i ∧ p i < 1) ∧ Matched P J Jz β p ∧
      Vanishing (fun i => output (H i) (p i) (t i)) ∧ ¬SignalGain H p := by
  intro t p H
  have h : Tendsto t atTop atTop :=
    duration_top g 2 (by positivity : 0 ≤ 2*|J|) (abs_nonneg (J-Jz))
  have hv := faint_law h
  have hl : ∀ᶠ i in atTop, 0 < p i := by
    filter_upwards [h.eventually (eventually_gt_atTop 0)] with i hi
    unfold p faint
    positivity
  have hu := hv.1.eventually_lt_const zero_lt_one
  have he := (hot_match g hβ hz hj ht).mpr hv.1
  exact ⟨hl.and hu,he,(sample_iff g hj.ne (hl.mono fun _ hi => hi.le)
    (hu.mono fun _ hi => hi.le)).mpr hv.2,
    fun h' => ht.not_gt ((matched_signal_iff g hβ hz hj he (hl.mono fun _ hi => hi.le)
      (hu.mono fun _ hi => hi.le)).mp h')⟩

end Squeezing.DiffuseSpin
