import Kpz.ThermalPressure.SiteProfile
import Kpz.ThermalPressure.ProfileMoment

/-!
# The spatial moments at every inverse temperature

The moments of the change of the two-point function, of every order between
zero and two, grow with the two-thirds power of the time. Their limits are
those of the trace state on the dilated line.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalHierarchy Kpz.Profile Kpz.Singlet Filter MeasureTheory SchwartzMap
open Kpz.ThermalPressure.Pulse Kpz.Transport
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.ThermalDefect Kpz.ThermalDefect.Slots
open Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile.Scatter Kpz.Profile.Scatter.RectangleModule
open Kpz.Profile.Scatter.Cell
open scoped Topology InnerProductSpace

namespace Kpz.ThermalPressure.Kernel

variable {n d p m : ℕ} [NeZero d] [NeZero p] [NeZero m] {S : Kpz.LaxFamily.Setting n d}
  (hS : IsDefiningSU S) {site : RowIndex d}
  (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1))

/-- The spin at the sites of the chain with the flow `c`, with its dynamics in the infinite-volume
Gibbs state at the inverse temperature `β`. -/
abbrev siteCharges {c : Flows} (hc : width c + 1 ≤ m) (β : ℝ) {v : Fin n → ℝ} (hv : v ≠ 0) :=
  (chain hS D).physicalCharge hc v β
    (site_act hS D hv)

lemma has_profile [NeZero (d-1)] (hd₂ : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ} {Γ : ℝ → ℝ}
    (hΓ : StrongLimit q Γ) (hq : qᴴ = q) (hq₀ : q ≠ 0) (hqt : trace q = 0) {c : Flows}
    (hc : width c + 1 ≤ m) (β : ℝ) {v : Fin n → ℝ} (hv : v ≠ 0) :
    HasProfile (siteCharges hS D hc β hv).correlation Γ (flowScale hS D c β) := by
  intro R φ
  have h := flow_profile_rate hS D hd₂ hΓ hq hq₀ hqt hc β hv R φ
  rw [← (chain hS D).physical_susceptibility
    hc v β (site_act hS D hv)] at h
  exact h

/-- **The spatial moments of every flow with a nonzero time factor.** -/
theorem flow_moment [NeZero (d-1)] (hd₂ : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ} {Γ : ℝ → ℝ}
    (hΓ : StrongLimit q Γ) (hq : qᴴ = q) (hq₀ : q ≠ 0) (hqt : trace q = 0) {c : Flows}
    (hc : width c + 1 ≤ m) {β : ℝ} (hb : flowTime hS D c β ≠ 0)
    {v : Fin n → ℝ} (hv : v ≠ 0) {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ < 2) :
    Tendsto (fun t : ℝ => (siteCharges hS D hc β hv).correlation.moment ℓ t/t^(2*ℓ/3)) atTop
      (𝓝 (flowScale hS D c β^ℓ*momentCoefficient Γ ℓ)) :=
  (has_profile hS D hd₂ hΓ hq hq₀ hqt hc β hv).moment_tendsto (flowScale_pos hS D hb)
    (siteCharges hS D hc β hv).transform (RationalSquare.physical_upper _ hc v β _)
    hΓ hd₂ hq hq₀ hqt hℓ hℓ'

/-- **The variance of the integrated current of every flow with a nonzero time factor.** The spin
that crosses the middle of an open chain in the time `t` has, after the limit of an infinite chain,
a variance that grows as `t^{2/3}`. Its coefficient is the one of the trace state times the width
`flowScale` and the susceptibility. -/
theorem flow_variance [NeZero (d-1)] (hd₂ : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ} {Γ : ℝ → ℝ}
    (hΓ : StrongLimit q Γ) (hq : qᴴ = q) (hq₀ : q ≠ 0) (hqt : trace q = 0) {c : Flows}
    (hc : width c + 1 ≤ m) {β : ℝ} (hb : flowTime hS D c β ≠ 0)
    {v : Fin n → ℝ} (hv : v ≠ 0) :
    Tendsto (fun t : ℝ => limUnder atTop (finiteTransfer
      ((chain hS D).cellEnergy hc) β
      (cellSpin ((spin hS D).act v) m) t)/
        t^(2/3:ℝ)) atTop
      (𝓝 ((chain hS D).susceptibility v (β • c)*
        (flowScale hS D c β*momentCoefficient Γ 1))) := by
  have h := flow_moment hS D hd₂ hΓ hq hq₀ hqt hc hb hv one_pos one_lt_two
  have e : (2*1/3:ℝ) = 2*(1/3) := by norm_num
  rw [Real.rpow_one,e] at h
  have h₂ := (chain hS D).cut_variance hc v β
    (site_act hS D hv) (show (0:ℝ) < 1/3 by norm_num) h
  rw [show 2*(1/3) = (2/3:ℝ) by norm_num] at h₂
  exact h₂

/-- **The spatial moments of exchange at every inverse temperature.** -/
theorem site_moment [NeZero (d-1)] (hd₂ : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ} {Γ : ℝ → ℝ}
    (hΓ : StrongLimit q Γ) (hq : qᴴ = q) (hq₀ : q ≠ 0) (hqt : trace q = 0)
    (hc : width (Finsupp.single 0 1) + 1 ≤ m) (β : ℝ) {v : Fin n → ℝ} (hv : v ≠ 0)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ < 2) :
    Tendsto (fun t : ℝ => (siteCharges hS D hc β hv).correlation.moment ℓ t/t^(2*ℓ/3)) atTop
      (𝓝 (profileScale hS D β^ℓ*momentCoefficient Γ ℓ)) := by
  have h := flow_moment hS D hd₂ hΓ hq hq₀ hqt hc (flowTime_exchange hS D β) hv hℓ hℓ'
  rw [flowScale_exchange hS D β] at h
  exact h

/-- **The variance of the integrated current of exchange at every inverse
temperature.** -/
theorem site_variance [NeZero (d-1)] (hd₂ : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ} {Γ : ℝ → ℝ}
    (hΓ : StrongLimit q Γ) (hq : qᴴ = q) (hq₀ : q ≠ 0) (hqt : trace q = 0)
    (hc : width (Finsupp.single 0 1) + 1 ≤ m) (β : ℝ) {v : Fin n → ℝ} (hv : v ≠ 0) :
    Tendsto (fun t : ℝ => limUnder atTop (finiteTransfer
      ((chain hS D).cellEnergy hc) β
      (cellSpin ((spin hS D).act v) m) t)/
        t^(2/3:ℝ)) atTop
      (𝓝 ((chain hS D).susceptibility v
        (Finsupp.single 0 β)*(profileScale hS D β*momentCoefficient Γ 1))) := by
  have h := flow_variance hS D hd₂ hΓ hq hq₀ hqt hc (flowTime_exchange hS D β) hv
  rw [flowScale_exchange hS D β,smul_exchange] at h
  exact h

end Kpz.ThermalPressure.Kernel
