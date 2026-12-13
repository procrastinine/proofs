module

public import Squeezing.LayerCalibration

@[expose] public section

/-!
# Unique finite-temperature crossings

For every target with the correct limiting energy density, there is
a unique positive inverse temperature attaining the target in every
sufficiently large volume. All these temperatures converge to the
one used in the calibration.
-/

noncomputable section
namespace Squeezing.Layer.Thermal

open Filter QuarticThermal.Distance
open scoped Topology

variable {J κ β m ε : ℝ} {S : ℕ → ℝ}

namespace Form

variable (F : Form)

def temperature (n : ℕ) (J κ s : ℝ) : ℝ := by
  classical
  exact if h : ∃ t, F.mean n J κ t = s then h.choose else 0

theorem temperature_eq {n : ℕ} {s : ℝ} (h : ∃ t, F.mean n J κ t = s) :
    F.mean n J κ (F.temperature n J κ s) = s := by
  classical
  rw [temperature,dite_eq_left h]
  exact h.choose_spec

theorem bracket (p : Calibration J κ β m)
    (hS : Tendsto (fun n => S n / volume n) atTop (𝓝 (-J/4))) (he : 0 < ε) :
    ∀ᶠ n in atTop,
      let t := F.temperature n J κ (S n)
      0 < t ∧ |t-β| < ε ∧ F.mean n J κ t = S n ∧
        ∀ α, F.mean n J κ α = S n → α = t := by
  obtain ⟨a,b,ha,h₁,h₂,h₃,h₄,h₅,h₆⟩ := p.neighbors he
  obtain ⟨r,hr⟩ := ordered_exists h₅
  obtain ⟨s,hs⟩ := ordered_exists h₆
  have hot := limiting_strict p.exchange p.hidden hr p.spin h₂
  have cold := limiting_strict p.exchange p.hidden p.spin hs h₃
  rw [p.exact_limit] at hot cold
  have hu := F.energy_limit hr p.hidden.le ha tendsto_const_nhds
  have hv := F.energy_limit hs p.hidden.le (p.temperature.trans h₃) tendsto_const_nhds
  filter_upwards [volume_large,hS.eventually_lt hu hot,hv.eventually_lt hS cold]
    with n hn hhot hcold
  rw [div_lt_div_iff_of_pos_right (volume_pos hn)] at hhot hcold
  have hstrict : StrictAnti (F.mean n J κ) :=
    law_strict (F.level n J κ) (a:=b) (b:=a) (hcold.trans hhot).ne
  have hcont : Continuous (F.mean n J κ) := law_continuous _
  obtain ⟨t,ht,hmatch⟩ := intermediate_value_Ioo' (h₂.trans h₃).le hcont.continuousOn
    (show S n ∈ Set.Ioo _ _ from ⟨hcold,hhot⟩)
  have ht' := F.temperature_eq (J:=J) (κ:=κ) (n:=n) (s:=S n) ⟨t,hmatch⟩
  have hsame := hstrict.injective (ht'.trans hmatch.symm)
  dsimp only
  rw [hsame]
  exact ⟨ha.trans ht.1,abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩,
    hmatch,fun α hα => hstrict.injective (hα.trans hmatch.symm)⟩

theorem temperature_limit (p : Calibration J κ β m)
    (hS : Tendsto (fun n => S n / volume n) atTop (𝓝 (-J/4))) :
    Tendsto (fun n => F.temperature n J κ (S n)) atTop (𝓝 β) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [F.bracket p hS he] with n hn
  rw [Real.dist_eq]
  exact hn.2.1

theorem unique (p : Calibration J κ β m)
    (hS : Tendsto (fun n => S n / volume n) atTop (𝓝 (-J/4))) :
    ∀ᶠ n in atTop, ∃! α : ℝ, 0 < α ∧ F.mean n J κ α = S n := by
  filter_upwards [F.bracket p hS zero_lt_one] with n hn
  exact ⟨_,⟨hn.1,hn.2.2.1⟩,fun α hα => hn.2.2.2 α hα.2⟩

theorem separate_temperatures (G : Form) (p : Calibration J κ β m)
    (hS : Tendsto (fun n => S n / volume n) atTop (𝓝 (-J/4)))
    (h : F.effective κ β = G.effective κ β) :
    Tendsto (fun n =>
      let t := F.temperature n J κ (S n)
      let t' := G.temperature n J κ (S n)
      distance (F.measured n (t*J) κ t) (G.measured n (t'*J) κ t')) atTop (𝓝 0) := by
  refine F.matched G p.spin p.hidden.le p.temperature (F.temperature_limit p hS)
    (G.temperature_limit p hS) ?_ h
  filter_upwards [F.bracket p hS zero_lt_one,G.bracket p hS zero_lt_one] with n hf hg
  exact hf.2.2.1.trans hg.2.2.1.symm

end Form
end Squeezing.Layer.Thermal
