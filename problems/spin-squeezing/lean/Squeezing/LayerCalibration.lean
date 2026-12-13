module

public import Squeezing.LayerTemperature

@[expose] public section

/-!
# Fixed couplings for the matched polarized energy

Once $\beta J>2$, the measured magnet has a unique positive ordered
radius. The hidden dimer strength can be fixed independently of the
size so that the limiting thermal energy equals the prepared energy.
We prove existence and uniqueness of this coupling.
-/

noncomputable section
namespace Squeezing.Layer.Thermal

open Filter
open scoped Topology

def cooling (β κ : ℝ) := κ/8*Real.tanh (β*κ/4)

structure Calibration (J κ β m : ℝ) : Prop where
  exchange : 0 < J
  hidden : 0 < κ
  temperature : 0 < β
  ordered : 2 < β*J
  spin : Ordered (β*J) m
  condition : cooling β κ = J*(1/4-m^2)

variable {β α κ J m v : ℝ}

theorem cooling_continuous (β : ℝ) : Continuous (cooling β) :=
  (continuous_id'.div_const 8).mul
    (tanh_continuous.comp ((continuous_const.mul continuous_id').div_const 4))

theorem tanh_pos (hv : 0 < v) : 0 < Real.tanh v := by
  simpa only [Real.tanh_zero] using tanh_increasing hv

theorem cooling_strict (hβ : 0 < β) : StrictMonoOn (cooling β) (Set.Ioi 0) := by
  intro κ hκ γ hγ h
  have hk : 0 < κ := hκ
  have hg : 0 < γ := hγ
  exact mul_lt_mul_of_pos_of_nonneg' (by linarith)
    (tanh_increasing (show β*κ/4 < β*γ/4 by nlinarith)).le (tanh_pos (by positivity))
    (by positivity)

theorem cooling_temperature (hκ : 0 < κ) : StrictMono (fun t => cooling t κ) := by
  intro a b h
  exact mul_lt_mul_of_pos_left (tanh_increasing
    (show a*κ/4 < b*κ/4 by nlinarith)) (by positivity)

theorem cooling_exists (hβ : 0 < β) (hv : 0 < v) :
    ∃! κ : ℝ, 0 < κ ∧ cooling β κ = v := by
  let q := Real.tanh (β/4)
  let κ := 1+8*v/q
  have hq : 0 < q := tanh_pos (by positivity)
  have hk : 1 < κ := by unfold κ; exact lt_add_of_pos_right _ (by positivity)
  have he : v < cooling β κ := by
    have ht : q < Real.tanh (β*κ/4) := tanh_increasing (by nlinarith)
    apply lt_trans _ (mul_lt_mul_of_pos_left ht (show 0 < κ/8 by linarith))
    unfold κ
    field_simp
    linarith
  have h₀ : cooling β 0 < v := by simpa [cooling] using hv
  obtain ⟨x,hx,hh⟩ := intermediate_value_Ioo (show 0 ≤ κ by linarith)
    (cooling_continuous β).continuousOn (show v ∈ Set.Ioo _ _ from ⟨h₀,he⟩)
  refine ⟨x,⟨hx.1,hh⟩,fun y hy => ?_⟩
  exact (cooling_strict hβ).injOn hy.1 hx.1 (hy.2.trans hh.symm)

theorem ordered_unique (h : Ordered v m) {r : ℝ} (g : Ordered v r) : m = r := by
  by_contra hm
  exact lt_asymm (h.strict g.radius.le (Ne.symm hm)) (g.strict h.radius.le hm)

theorem calibration_exists (hJ : 0 < J) (hβ : 0 < β) (ho : 2 < β*J) :
    ∃ m, ∃! κ, Calibration J κ β m := by
  obtain ⟨m,h⟩ := ordered_exists ho
  have hp : 0 < J*(1/4-m^2) := mul_pos hJ (by nlinarith [h.radius,h.bound])
  obtain ⟨κ,⟨hκ,hk⟩,he⟩ := cooling_exists hβ hp
  exact ⟨m,κ,⟨hJ,hκ,hβ,ho,h,hk⟩,fun _ hh => he _ ⟨hh.hidden,hh.condition⟩⟩

theorem limiting_formula (J κ β m : ℝ) :
    limitingEnergy J κ β m = -J*m^2-cooling β κ := by
  rw [limitingEnergy,Dimer.mean_eq,cooling]
  ring

theorem limiting_strict (hJ : 0 < J) (hκ : 0 < κ) {a b r s : ℝ}
    (hr : Ordered (a*J) r) (hs : Ordered (b*J) s) (hab : a < b) :
    limitingEnergy J κ b s < limitingEnergy J κ a r := by
  have ht := hr.comparison hs (mul_lt_mul_of_pos_right hab hJ)
  have hh := pow_le_pow_left₀ hr.radius.le ht.le 2
  rw [limiting_formula,limiting_formula]
  linarith only [cooling_temperature hκ hab,mul_le_mul_of_nonneg_left hh hJ.le]

namespace Calibration

variable (p : Calibration J κ β m)
include p

theorem exact_limit : limitingEnergy J κ β m = -J/4 := by
  rw [limiting_formula,p.condition]
  ring

theorem neighbors {ε : ℝ} (he : 0 < ε) :
    ∃ a b : ℝ, 0 < a ∧ β-ε < a ∧ a < β ∧ β < b ∧ b < β+ε ∧ 2 < a*J ∧ 2 < b*J := by
  have ht : 2/J < β := (div_lt_iff₀ p.exchange).mpr p.ordered
  let a := max (2/J) (β-ε)
  have ha : a < β := max_lt ht (by linarith)
  have hu : 2/J ≤ a := le_max_left _ _
  have hv : β-ε ≤ a := le_max_right _ _
  have h₁ : 2/J < (a+β)/2 := by linarith
  have h₂ : 2/J < β+ε/2 := by linarith
  have hJ := p.exchange
  refine ⟨(a+β)/2,β+ε/2,lt_trans (by positivity) h₁,by linarith,by linarith,
    by linarith,by linarith,(div_lt_iff₀ p.exchange).mp h₁,(div_lt_iff₀ p.exchange).mp h₂⟩

end Calibration
end Squeezing.Layer.Thermal
