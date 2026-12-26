import Kpz.ThermalPressure.OriginHierarchy
import Kpz.ThermalPressure.OriginFrequency
import Kpz.ThermalPressure.KernelRecoverRate

/-!
# The time frequency at a site

The frequency of the time evolution of a flow in the joint spectral representation is a
combination of the rapidity derivatives at zero of the phase of the row whose register
has the shape of the site, with the coefficients of the flow. The frequency of the rows in the resolution of the time
frequency is therefore the time frequency itself, and the resolution is proved for the time
frequency.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalState.Fusion Kpz.ThermalDefect.Slots Kpz.Profile
open Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile.Scatter
open Kpz.Profile.Scatter.RectangleModule Kpz.Profile.Scatter.Cell MeasureTheory
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace Kpz.ThermalPressure.Kernel

open Origin

section Law

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  (hS : IsDefiningSU S) {site : RowIndex d}
  (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1))
  {ι : RowIndex d → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Nonempty (ι i)]
  {R : ∀ i : RowIndex d, RectangleModule (ι i) d (i.1.val+1) (i.2+1)}
  {m : ℕ} [NeZero m] {c : Flows} {hc : Periodic.width c + 1 ≤ m}
  {g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1}
  {v : Fin n → ℝ}
  {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {ρ : C(Ω,ℂ) →⋆ₐ[ℂ] (g.form.H →L[ℂ] g.form.H)}

/-- The time derivative of the charge of a cell under the flow `κ`, as a combination of the
derivations by the conserved charges. The Gibbs state may belong to another flow. -/
def flowVector (hS : IsDefiningSU S)
    (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)) (hc : Periodic.width c + 1 ≤ m)
    (g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1)
    (v : Fin n → ℝ) (κ : Flows) : g.form.H :=
  ∑ j ∈ κ.support, (κ j : ℂ) • g.form.embed (chargeVector
    (square D hS (rank_bound site)) m j
    (spinDensity (cellSpin ((spin hS D).act v) m)))

open Joint in
/-- The function `ω` is the frequency of the flow `κ` on the spectrum of the rows: it represents
the time derivative of the charge under this flow. -/
def IsFrequency (Dt : Transform ρ (cellCharge hS D
    hc g v)) (κ : Flows) (ω : Ω → ℝ) : Prop :=
  HasSymbol Dt (flowVector hS D hc g v κ) (fun x => (ω x : ℂ) * Complex.I)

open Joint Joint.RowFamily in
/-- **The origin law.** The combination of the rapidity derivatives at zero of the phase of the
row of the shape of the site, with the coefficients of a flow, is the frequency of this flow. -/
theorem frequency_symbol (X : Rows hS D R hc g v)
    (hv : v ≠ 0) (A : Model g.equilibrium (X.family hv).operators ρ)
    (Dt : Transform ρ (cellCharge hS D hc g v))
    {κ : Flows} (hκ : Periodic.width κ + 1 ≤ m) :
    IsFrequency hS D Dt κ (frequency ((extend A Dt site).F) κ 1) := by
  have hΓ (u : ℝ) {r : ℕ} (Y : ChainOp p r) :
      (rowGate (rectangleRow hS (i := site) D (R site)) u).TcU Y =
        (Range.Row.physicalGate (square D hS (rank_bound site)) u).TcU Y :=
    row_sweep hS D (R site) u Y
  have hT := fun u a => (X.realizes site u).action a
  unfold IsFrequency flowVector
  by_cases h₀ : κ.support = ∅
  · rw [h₀,sum_empty]
    refine (HasSymbol.zero Dt).congr (ae_of_all _ fun x => ?_)
    have h₁ : frequency ((extend A Dt site).F) κ 1 x = 0 := by
      unfold frequency observation
      rw [h₀,sum_empty]
    simp only [h₁,Complex.ofReal_zero,zero_mul,Pi.zero_apply]
  · obtain ⟨j₀,hj₀⟩ := nonempty_iff_ne_empty.mpr h₀
    have hw (j : ℕ) (hj : j ∈ κ.support) : j + 2 ≤ width κ := width_le.mp le_rfl j hj
    have hw₀ := hw j₀ hj₀
    have hK : width κ - 1 + 2 ≤ m := by omega
    exact (extend A Dt site).flow
      (V := fun a => g.form.embed a) (J := fun k a => rowJet _ g hΓ k a)
      (δ := fun j a => chargeVector _ m j a) (K := width κ - 1)
      (fun a => rowJet_zero _ g hΓ (fun u => (X.cut site u).T) hT
        (by omega) a)
      (fun k hk a => rowJet_succ _ g hΓ (by omega) a)
      (fun a => row_taylor _ g hΓ (fun u => (X.cut site u).T) hT hK a)
      rfl (fun j hj => by have := hw j hj; omega)

open Joint Joint.RowFamily in
/-- The frequency of a flow is almost everywhere the frequency of the row of the shape of the site. -/
theorem frequency_time (X : Rows hS D R hc g v)
    (hv : v ≠ 0) (A : Model g.equilibrium (X.family hv).operators ρ)
    (Dt : Transform ρ (cellCharge hS D hc g v))
    {κ : Flows} (hκ : Periodic.width κ + 1 ≤ m) {ω : Ω → ℝ} (hω : IsFrequency hS D Dt κ ω) :
    ∀ᵐ x ∂cyclicLaw ρ (cellCharge hS D hc g v),
      frequency ((extend A Dt site).F) κ 1 x = ω x := by
  filter_upwards [(frequency_symbol hS D X hv A Dt hκ).unique hω] with x hx
  exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hx

end Law

section Resolution

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  {hS : IsDefiningSU S} {site : RowIndex d}
  {D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)} {m : ℕ} [NeZero m] {c κ : Flows} {hc : Periodic.width c + 1 ≤ m}
  {F : PhysicalFamily (square D hS (rank_bound site))
    site}
  {g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1}
  {v : Fin n → ℝ} {T : Fusion.AtomTable}
  {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {ρ : C(Ω,ℂ) →⋆ₐ[ℂ] (g.form.H →L[ℂ] g.form.H)}

open Joint Joint.RowFamily in
/-- **The resolution of the time frequency at a site**: for an interval of momenta of length `ℓ`
between `N^(-a)` and one, about `k₀`, and a cutoff scale at most `N`, the mean over the interval of the deviation of the frequency
`ω` of a flow from its band approximation is bounded by `D_I² (1 + |J| M) (1 + log N)^14 + N^(-L)`, up to
a constant factor. Here `D_I` is the largest value of `|1 - e^(-ik)|` on the interval and `J` is
the time factor. -/
theorem interval_resolution_time (hF : Canonical hS D F)
    (hT : F.spectrum T) (hκ : Periodic.width κ + 1 ≤ m)
    (ϑ : TimeWeight F T hc κ)
    (X : FamilyRows hS D F hc g v) (hv : v ≠ 0)
    (hR : DoubleRows.Separated (registers F) S v)
    (he : ‖cellCharge hS D hc g v‖ = 1)
    (C : Cutoff) (a L₀ : ℕ) :
    ∃ C₀ : ℝ, ∀ (A : Model g.equilibrium (X.family hv).operators ρ)
      (Dt : Transform ρ (cellCharge hS D hc g v))
      {N k₀ ℓ M : ℝ}, 2 ≤ N → 1 ≤ ℓ * N^a → ℓ ≤ 1 → 2 ≤ M → Fusion.width site ≤ M →
      M ≤ N → ∀ ω : Ω → ℝ,
      IsFrequency hS D Dt κ ω →
      IntegrableOn (fun w => ω w - RowSum.band (fun j => (RowFamily.extend A Dt j).F)
          (Rows.tiltWeight F T hc)
          ϑ.W 1 C M w)
        (A.interval k₀ ℓ)
        (cyclicLaw ρ (cellCharge hS D hc g v)) ∧
      (∫ w in A.interval k₀ ℓ, |ω w - RowSum.band (fun j => (RowFamily.extend A Dt j).F)
          (Rows.tiltWeight F T hc)
          ϑ.W 1 C M w|
          ∂(cyclicLaw ρ (cellCharge hS D hc g v))) / ℓ ≤
        C₀ * (chordSup k₀ ℓ ^ 2 * (1 + ‖(ϑ.J : ℂ)‖ * M) * (1 + Real.log N)^14 + 1/N^L₀) := by
  obtain ⟨C₀,hC⟩ := interval_resolution (ρ := ρ) hF hT ϑ X hv hR he C a L₀
  refine ⟨C₀,fun A Dt N k₀ ℓ M hN hℓN hℓ1 hM hwidth hMN ω hω => ?_⟩
  obtain ⟨hint,hb⟩ := hC A Dt hN hℓN hℓ1 hM hwidth hMN
  have hae : (fun w => RowSum.deviation (fun j => (RowFamily.extend A Dt j).F)
        site κ
        (Rows.tiltWeight F T hc)
        ϑ.W 1 C M w) =ᵐ[
      (cyclicLaw ρ (cellCharge hS D
        hc g v)).restrict (A.interval k₀ ℓ)]
      (fun w => ω w - RowSum.band (fun j => (RowFamily.extend A Dt j).F)
          (Rows.tiltWeight F T hc)
          ϑ.W 1 C M w) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [frequency_time hS D X hv A Dt hκ hω] with w hw
    unfold RowSum.deviation
    rw [hw]
  refine ⟨hint.congr_fun_ae hae,?_⟩
  have h := integral_congr_ae (hae.fun_comp abs)
  simp only [Function.comp_def] at h
  rw [← h]
  exact hb

end Resolution

end Kpz.ThermalPressure.Kernel
