module

public import Squeezing.LayerProbabilities

@[expose] public section

/-!
# The energy density and the bounded total mismatch

At a common inverse temperature all positive forms give the same
extensive contribution to the energy, up to an error bounded in the
volume. This is stronger than convergence of their energy densities.
It controls the change in the Gibbs state between two exact energy
matches.
-/

noncomputable section
namespace Squeezing.Layer.Thermal

open Filter
open scoped Topology

variable {β κ J m : ℝ} {A : ℕ → ℝ}

def commonEnergy (n : ℕ) (J κ α : ℝ) :=
  -J*volume n*radiusMean n (α*J) + (n:ℝ)*Dimer.meanBond κ α

def limitingEnergy (J κ β m : ℝ) :=
  -J*m^2 + Dimer.meanBond κ β/2

theorem common_limit (ho : Ordered (β*J) m) (κ : ℝ) (hA : Tendsto A atTop (𝓝 β)) :
    Tendsto (fun n => commonEnergy n J κ (A n) / volume n) atTop
      (𝓝 (limitingEnergy J κ β m)) := by
  have hn := radiusMean_limit ho (hA.mul_const J)
  have hν := ((Dimer.nu_continuous κ).tendsto β).comp hA
  have hd := ((hν.sub_const (1/4)).const_mul κ).div_const 2
  apply ((hn.const_mul (-J)).add hd).congr'
  filter_upwards [volume_large] with n h
  have ht : 0 < (n:ℝ) := by exact_mod_cast h
  rw [commonEnergy,Dimer.meanBond,volume,Function.comp_apply]
  field_simp

namespace Form

variable (F : Form)

theorem exchange_error (ho : Ordered (β*J) m) (κ : ℝ) (hβ : 0 < β)
    (hA : Tendsto A atTop (𝓝 β)) :
    Tendsto (fun n => volume n*|F.exchangeMean n J κ (A n)-radiusMean n (A n*J)|)
      atTop (𝓝 0) := by
  have hc := half_pos hβ
  have ht := (deficit_limit ho (hA.mul_const J) (mul_pos hc F.lower_pos)).div_const
    (Real.exp (-(2*β*F.d)))
  rw [zero_div] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [volume_large] with n hn
    exact mul_nonneg (volume_pos hn).le (abs_nonneg _)
  filter_upwards [volume_large,temperature_band hβ hA] with n hn ha
  have hw := F.w_lower hn κ (hc.le.trans ha.1) ha.2 0
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero,Real.exp_zero,mul_one] at hw
  have hh := radialMean_error hn (A n*J) ho.radius (mul_pos hc F.lower_pos)
    (F.w_pos n κ (A n)) (F.w_upper n κ hc ha.1)
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (volume_pos hn).le
  apply hh.trans
  apply div_le_div_of_nonneg_left _ (Real.exp_pos _) hw
  have := volume_pos hn
  have := rare_nonneg hn (A n*J) m (m/2)
  unfold deficit
  positivity

theorem exchange_limit (ho : Ordered (β*J) m) (κ : ℝ) (hβ : 0 < β)
    (hA : Tendsto A atTop (𝓝 β)) :
    Tendsto (fun n => F.exchangeMean n J κ (A n)) atTop (𝓝 (m^2)) := by
  have ht := (F.exchange_error ho κ hβ hA).mul inv_volume
  rw [zero_mul] at ht
  have he : Tendsto (fun n => F.exchangeMean n J κ (A n)-radiusMean n (A n*J))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply ht.congr'
    filter_upwards [volume_large] with n hn
    have := volume_pos hn
    rw [Function.comp_apply]
    field_simp
  simpa only [sub_add_cancel,zero_add] using!
    he.add (radiusMean_limit ho (hA.mul_const J))

theorem bounded_error (ho : Ordered (β*J) m) (hκ : 0 ≤ κ)
    (hβ : 0 < β) (hA : Tendsto A atTop (𝓝 β)) :
    ∃ K > 0, ∀ᶠ n in atTop, |F.mean n J κ (A n) - commonEnergy n J κ (A n)| ≤ K := by
  have hc := half_pos hβ
  have hu : 0 < 2*β := by positivity
  let L := F.costBound κ (β/2) (2*β) * F.multiplier (F.rate (β/2)) (2*β)
  have hp : 0 < L := mul_pos (F.costBound_pos hκ hc hu)
    (F.multiplier_pos (F.rate_pos hc) hu)
  have ht := ((F.exchange_error ho κ hβ hA).const_mul |J|)
  rw [mul_zero] at ht
  refine ⟨1+L,by positivity,?_⟩
  filter_upwards [volume_large,temperature_band hβ hA,ht.eventually (eventually_lt_nhds
    zero_lt_one)] with n hn ha he
  have hz := F.denominator_pos n (A n*J) κ (A n)
  have hr : |mass n (A n*J) (F.remainder n κ (A n)) / F.denominator n (A n*J) κ (A n)| ≤ L := by
    rw [abs_div,abs_of_pos hz,div_le_iff₀ hz]
    exact F.remainder_mass hn _ hκ hc ha.1 ha.2
  rw [mean_formula F hn,commonEnergy,
    show ∀ x y t s z : ℝ, -J*x*y+t+z-(-J*x*s+t) = -J*(x*(y-s))+z from
      fun _ _ _ _ _ => by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_neg,abs_mul,abs_of_pos (volume_pos hn)]
  exact add_le_add he.le hr

theorem energy_limit (ho : Ordered (β*J) m) (hκ : 0 ≤ κ) (hβ : 0 < β)
    (hA : Tendsto A atTop (𝓝 β)) :
    Tendsto (fun n => F.mean n J κ (A n)/volume n) atTop
      (𝓝 (limitingEnergy J κ β m)) := by
  obtain ⟨K,hK,h⟩ := F.bounded_error ho hκ hβ hA
  have he : Tendsto (fun n => (F.mean n J κ (A n)-commonEnergy n J κ (A n))/volume n)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have ht := inv_volume.const_mul K
    rw [mul_zero] at ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    · exact Eventually.of_forall fun _ => abs_nonneg _
    filter_upwards [volume_large,h] with n hn hk
    rw [Function.comp_apply,abs_div,abs_of_pos (volume_pos hn),←mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right hk (volume_pos hn).le
  simpa only [sub_div,sub_add_cancel,zero_add] using! he.add (common_limit ho κ hA)

theorem mismatch (G : Form) (ho : Ordered (β*J) m) (hκ : 0 ≤ κ) (hβ : 0 < β)
    (hA : Tendsto A atTop (𝓝 β)) :
    ∃ K > 0, ∀ᶠ n in atTop, |F.mean n J κ (A n)-G.mean n J κ (A n)| ≤ K := by
  obtain ⟨K,hK,h⟩ := F.bounded_error ho hκ hβ hA
  obtain ⟨L,hL,g⟩ := G.bounded_error ho hκ hβ hA
  refine ⟨K+L,add_pos hK hL,?_⟩
  filter_upwards [h,g] with n hf hg
  apply (abs_sub_le _ (commonEnergy n J κ (A n)) _).trans
  rw [abs_sub_comm _ (G.mean _ _ _ _)]
  exact add_le_add hf hg

end Form
end Squeezing.Layer.Thermal
