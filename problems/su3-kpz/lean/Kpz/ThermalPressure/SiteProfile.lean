import Kpz.ThermalPressure.ThermalProfile
import Kpz.ThermalCells.SiteLimit

/-!
# The equilibrium profile at every inverse temperature

The two-point function of the spin on the infinite chain is the thermodynamic limit of the one on
periodic chains, and it does not depend on the size of the cells used in the proof. This gives
the profile of every flow at every inverse temperature, including zero, where the state is the
trace and the time factor is the coefficient of exchange. For the exchange interaction the time
factor is positive at every temperature, so the profile has no exception.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalHierarchy Kpz.Profile Kpz.Singlet Filter MeasureTheory SchwartzMap
open Kpz.ThermalPressure.Pulse
open scoped Topology InnerProductSpace

namespace Kpz.Yangian.RationalSquare
open Cells Periodic Kpz.ThermalPressure.Origin Kpz.ThermalTransport.Equilibrium.Offset

variable {N d m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows}

/-- The spin operator at a site, as a density of its cell. -/
lemma siteVector_cell (q : One d) (i : Fin m) (x : ℤ) :
    translate (carry i x) (spinDensity (inside (slot i x) q)) = siteVector (m := m) q (i.val + x) := by
  apply Subtype.ext
  change Sh _ (qv (inside _ q) 0) = qv (inside _ q) _
  rw [Sh_qv,zero_add]
  rfl

/-- The correlation function does not depend on the size of the cells. -/
theorem correlation_cell {k : ℕ} [NeZero k] (hc : width c + 1 ≤ m) (hk : width c + 1 ≤ k)
    (v : Fin N → ℝ) (β : ℝ) (hv : V.act v ≠ 0) (t : ℝ) (x : ℤ) :
    (Q.physicalCharge hk v β hv).correlation.C t x =
      (Q.physicalCharge hc v β hv).correlation.C t x :=
  tendsto_nhds_unique (Q.spin_factorial hk v β hv t x) (Q.spin_factorial hc v β hv t x)

/-- The physical correlation as a matrix element between the spins of two sites. -/
theorem physical_sites (hc : width c + 1 ≤ m) (v : Fin N → ℝ) (β : ℝ) (hv : V.act v ≠ 0) (t : ℝ)
    (x : ℤ) : (Q.physicalCharge hc v β hv).correlation.C t x =
      (⟪(Q.cellLimit hc β).form.embed (siteVector (m := m) (V.act v) 0),
        (Q.cellLimit hc β).form.U t
          ((Q.cellLimit hc β).form.embed (siteVector (m := m) (V.act v) x))⟫_ℂ).re := by
  have h₀ : ((0 : Fin m).val:ℤ) = 0 := rfl
  have h₁ : spinDensity (inside (0 : Fin m) (V.act v)) = siteVector (m := m) (V.act v) 0 := by
    have h := siteVector_cell (V.act v) (0 : Fin m) 0
    have h₂ : slot (0 : Fin m) 0 = 0 := by
      apply Fin.ext
      simp [slot]
    have h₃ : carry (0 : Fin m) 0 = 0 := by simp [carry]
    rw [h₂,h₃,h₀,add_zero] at h
    rw [← h]
    apply Subtype.ext
    exact (Sh_zero _).symm
  rw [Q.spin_kernel hc v β hv t x 0]
  unfold slotKernel
  rw [InvariantForm.commute,InvariantForm.T_embed,siteVector_cell,h₀,zero_add,h₁]

end Kpz.Yangian.RationalSquare

namespace Kpz.ThermalPressure.Kernel
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.ThermalDefect Kpz.ThermalDefect.Slots
open Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile.Scatter Kpz.Profile.Scatter.RectangleModule
open Kpz.Profile.Scatter.Cell

variable {n d p m : ℕ} [NeZero d] [NeZero p] [NeZero m] {S : Kpz.LaxFamily.Setting n d}
  (hS : IsDefiningSU S) {site : RowIndex d}
  (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1))

lemma site_act {v : Fin n → ℝ} (hv : v ≠ 0) : (spin hS D).act v ≠ 0 :=
  (spin hS D).act_ne_zero (spin_positive hS D) v hv

/-- The two-point function `Re ω_β(q_0 τ_t(q_x))` of the flow `c` on rectangular sites, in the
infinite-volume Gibbs state at the inverse temperature `β`. The exchange chain is the flow
`c = e₀`. -/
def spinCorrelation {c : Flows} (hc : width c + 1 ≤ m) (β : ℝ) {v : Fin n → ℝ}
    (hv : v ≠ 0) (t : ℝ) (x : ℤ) : ℝ :=
  ((chain hS D).physicalCharge hc v β
    (site_act hS D hv)).correlation.C t x

lemma spinCorrelation_site {c : Flows} {k : ℕ} [NeZero k] (hc : width c + 1 ≤ m)
    (hk : width c + 1 ≤ k) (β : ℝ) {v : Fin n → ℝ} (hv : v ≠ 0) (t : ℝ) (x : ℤ) :
    siteCorrelation hS D hk
      ((chain hS D).cellLimit hk β) v t x =
        spinCorrelation hS D hc β hv t x :=
  ((chain hS D).physical_sites hk v β
    (site_act hS D hv) t x).symm.trans
      ((chain hS D).correlation_cell hc hk v β
        (site_act hS D hv) t x)

lemma smul_width (c : Flows) (β : ℝ) : width (β • c) ≤ width c :=
  width_le.mpr fun j hj => width_le.mp le_rfl j (Finsupp.support_smul hj)

lemma single_width (b : ℝ) : width (Finsupp.single 0 b) ≤ 2 := by
  apply width_le.mpr
  intro k hk
  have := Finsupp.support_single_subset hk
  simp only [Finset.mem_singleton] at this
  omega

/-- **The equilibrium profile of every flow, with a rate.** At the time `τN³` and on the spatial
scale `N²` the two-point function is, against every Schwartz function, the profile of the trace
state on a line dilated by `|τ|^{2/3}` times `flowScale`, multiplied by the susceptibility. The
error is a power of `N`, uniformly over bounded `τ`. The scale vanishes only when the time factor
does. The inverse temperature is an arbitrary real number. -/
theorem flow_profile_rate [NeZero (d-1)] (hd₂ : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ} {Γ : ℝ → ℝ}
    (hΓ : StrongLimit q Γ) (hq : qᴴ = q) (hq₀ : q ≠ 0) (hqt : trace q = 0) {c : Flows}
    (hc : width c + 1 ≤ m) (β : ℝ) {v : Fin n → ℝ} (hv : v ≠ 0)
    (R : ℝ) (φ : 𝓢(ℝ,ℂ)) :
    ∃ B δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℝ in atTop, ∀ τ : ℝ, |τ| ≤ R →
      ∀ hs : |τ|^(2/3:ℝ)*flowScale hS D c β ≠ 0,
      ‖(∑' x : ℤ, φ ((x:ℝ)/N^2)*(spinCorrelation hS D hc β hv (τ*N^3) x:ℂ)) -
        ((chain hS D).susceptibility v (β • c):ℂ)*
        testLimit Γ (dilate (|τ|^(2/3:ℝ)*flowScale hS D c β) hs φ)‖ ≤ B*N^(-δ) := by
  have hw := smul_width c β
  have hk : width c + 1 ≤ width c + 3 := by omega
  have hb : width (β • c) + 1 ≤ width c + 3 := by omega
  have h₁ : width unitFlow + 1 ≤ width c + 3 := by
    have := single_width 1
    change width (Finsupp.single 0 1) + 1 ≤ _
    omega
  have hs (τ : ℝ) : |flowTime hS D c β*τ|^(2/3:ℝ)/spaceRate hS D (β • c) =
      |τ|^(2/3:ℝ)*flowScale hS D c β := by
    rw [mul_comm (flowTime hS D c β),abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
      flowScale,mul_div_assoc]
  obtain ⟨B,δ,hδ,h⟩ := flow_rate hS D hk
    ((chain hS D).cellLimit hk β) hd₂ hΓ hq hq₀ hqt
    h₁ hb hv R φ
  refine ⟨B,δ,hδ,h.mono fun N hN τ hτ hs' => ?_⟩
  have h₂ := hN τ hτ (by rw [hs]; exact hs')
  simp only [hs,spinCorrelation_site hS D hc hk β hv] at h₂
  exact h₂

/-- **The equilibrium profile of every flow with a nonzero time factor.** The spins are at the
sites of a chain of rectangular spins, `S` is their two-point function for the dynamics and the Gibbs
state of the flow `c`, and `Γ` is the limiting profile of the trace state. At the time `N³` and on
the spatial scale `N²` the two-point function converges, against every Schwartz function, to the
profile of the trace state on a line dilated by `flowScale`, times the susceptibility. -/
theorem flow_profile [NeZero (d-1)] (hd₂ : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ} {Γ : ℝ → ℝ}
    (hΓ : StrongLimit q Γ) (hq : qᴴ = q) (hq₀ : q ≠ 0) (hqt : trace q = 0) {c : Flows}
    (hc : width c + 1 ≤ m) {β : ℝ} (hb : flowTime hS D c β ≠ 0)
    {v : Fin n → ℝ} (hv : v ≠ 0) (φ : 𝓢(ℝ,ℂ)) :
    Tendsto (fun N : ℝ => ∑' x : ℤ, φ ((x:ℝ)/N^2)*(spinCorrelation hS D hc β hv (N^3) x:ℂ)) atTop
      (𝓝 (((chain hS D).susceptibility v
          (β • c):ℂ)*
        testLimit Γ (dilate (flowScale hS D c β) (flowScale_pos hS D hb).ne' φ))) := by
  obtain ⟨B,δ,hδ,h⟩ := flow_profile_rate hS D hd₂ hΓ hq hq₀ hqt hc β hv 1 φ
  have h₁ : |(1:ℝ)|^(2/3:ℝ)*flowScale hS D c β = flowScale hS D c β := by
    rw [abs_one,Real.one_rpow,one_mul]
  refine tendsto_of_rate (B := B) hδ ?_
  filter_upwards [h] with N hN
  have h₂ := hN 1 (le_of_eq abs_one) (by rw [h₁]; exact (flowScale_pos hS D hb).ne')
  simpa only [h₁,one_mul] using h₂

lemma smul_exchange (β : ℝ) : β • (Finsupp.single 0 1 : Flows) = Finsupp.single 0 β := by
  rw [Finsupp.smul_single,smul_eq_mul,mul_one]

/-- The time factor of exchange does not vanish. -/
lemma flowTime_exchange (β : ℝ) : flowTime hS D (Finsupp.single 0 1) β ≠ 0 := by
  rcases eq_or_ne β 0 with rfl | hβ
  · rw [flowTime_zero,Finsupp.single_eq_same,mul_one]
    exact (ratio_pos site).ne'
  rw [flowTime_ne hS D _ hβ,smul_exchange]
  exact div_ne_zero (timeSpeed_ne hS D hβ) hβ

/-- **The equilibrium profile of exchange with a rate.** The scale is `|τ|^{2/3}` times
`profileScale`, which does not vanish at any temperature. -/
theorem site_rate [NeZero (d-1)] (hd₂ : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ} {Γ : ℝ → ℝ}
    (hΓ : StrongLimit q Γ) (hq : qᴴ = q) (hq₀ : q ≠ 0) (hqt : trace q = 0)
    (hc : width (Finsupp.single 0 1) + 1 ≤ m) (β : ℝ) {v : Fin n → ℝ} (hv : v ≠ 0)
    (R : ℝ) (φ : 𝓢(ℝ,ℂ)) :
    ∃ B δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℝ in atTop, ∀ τ : ℝ, |τ| ≤ R →
      ∀ hs : |τ|^(2/3:ℝ)*profileScale hS D β ≠ 0,
      ‖(∑' x : ℤ, φ ((x:ℝ)/N^2)*(spinCorrelation hS D hc β hv (τ*N^3) x:ℂ)) -
        ((chain hS D).susceptibility v
          (Finsupp.single 0 β):ℂ)*
        testLimit Γ (dilate (|τ|^(2/3:ℝ)*profileScale hS D β) hs φ)‖ ≤ B*N^(-δ) := by
  have h := flow_profile_rate hS D hd₂ hΓ hq hq₀ hqt hc β hv R φ
  rw [flowScale_exchange hS D β,smul_exchange] at h
  exact h

/-- **The equilibrium profile of exchange at every inverse temperature.** The spins are at the sites
of a chain of rectangular spins with exchange interaction, `S` is their two-point function in the Gibbs
state, and `Γ` is the limiting profile of the trace state. At the time `N³` and on the spatial
scale `N²` the two-point function converges, against every Schwartz function, to the profile of
the trace state on a line dilated by `profileScale`, times the susceptibility. -/
theorem site_profile [NeZero (d-1)] (hd₂ : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ} {Γ : ℝ → ℝ}
    (hΓ : StrongLimit q Γ) (hq : qᴴ = q) (hq₀ : q ≠ 0) (hqt : trace q = 0)
    (hc : width (Finsupp.single 0 1) + 1 ≤ m) (β : ℝ) {v : Fin n → ℝ} (hv : v ≠ 0)
    (φ : 𝓢(ℝ,ℂ)) :
    Tendsto (fun N : ℝ => ∑' x : ℤ, φ ((x:ℝ)/N^2)*(spinCorrelation hS D hc β hv (N^3) x:ℂ)) atTop
      (𝓝 (((chain hS D).susceptibility v
          (Finsupp.single 0 β):ℂ)*
        testLimit Γ (dilate (profileScale hS D β) (profileScale_pos hS D β).ne' φ))) := by
  have h := flow_profile hS D hd₂ hΓ hq hq₀ hqt hc (flowTime_exchange hS D β) hv φ
  simp only [flowScale_exchange hS D β,smul_exchange] at h
  exact h

end Kpz.ThermalPressure.Kernel
