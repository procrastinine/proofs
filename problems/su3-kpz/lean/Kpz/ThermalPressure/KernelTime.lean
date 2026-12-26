import Kpz.ThermalPressure.KernelApprox
import Kpz.ThermalPressure.WindowMono

/-!
# The time chart at the Gibbs point of the rows

The weights of the time chart are taken along the ray from the tracial
point to the flows `c`. At the end of the ray the partition ratios of the
rows, and with them the weight of the vertical channel, coincide with
those of the constant line at `c` that enter the fusion limit of the
pair. For the physical family this gives the kernel identity and the
weight law of the time frequency with the weight of the fusion limit.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy MeasureTheory
open scoped ComplexConjugate ENNReal

namespace Kpz.ThermalPressure.Kernel

section Ray
open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell Kpz.Profile.Scatter
open Kpz.ThermalState.Fusion Kpz.ThermalDefect.Slots
variable {k d N m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N}
  {V : LaxFamily.Rep G (Fin d)} {Q : RationalSquare V} {c : Flows}

lemma affine_bond (x : Coeff m) (β : ℝ) (hc : width c + 1 ≤ m) (hx : β • x.val = c) :
    affineBond (Q.cellEnergy (affine Q 0 x).base) (Q.cellEnergy (affine Q 0 x).direction) β =
      Q.cellEnergy hc := by
  have he : (0:Flows) + β • x.val = c := by rw [zero_add,hx]
  subst he
  exact (bond_affine Q (fits (0 : Coeff m)) (fits x) β hc).symm

/-- At the point `β` of the ray from the tracial point in the direction `x` the partition ratios
are those of the constant line at `β x`. -/
lemma ratios_affine (rows : RowIndex k → SpectralRow Q) (x : Coeff m) (β : ℝ)
    (hc : width c + 1 ≤ m) (hx : β • x.val = c) :
    ratios (affine Q 0 x) rows β = ratios (still hc) rows 0 := by
  funext j u
  change (((rows j).curve (affine Q 0 x)).row β u).z
      (affineBond (Q.cellEnergy (affine Q 0 x).base) (Q.cellEnergy (affine Q 0 x).direction) β) =
    (((rows j).curve (still hc)).row 0 u).z
      (affineBond (Q.cellEnergy (still hc).base) (Q.cellEnergy (still hc).direction) 0)
  rw [still_value,affine_bond x β hc hx]
  have he : entrance Q m (rows j).U c u = entrance Q m (rows j).U (0 : Coeff m).val u +
      (β:ℂ) • entrance Q m (rows j).U x.val u := by
    have h : (0 : Coeff m).val + β • x.val = c := by
      rw [← hx]; exact zero_add _
    unfold entrance
    rw [← h]
    exact response_affine Q m _ _ _ β
  unfold Row.z Curve.row SpectralRow.curve
  simp only [affine,still,he,Complex.ofReal_zero,zero_smul,add_zero]

lemma tilt_affine (rows : RowIndex k → SpectralRow Q) (M : Family k) (x : Coeff m) (β : ℝ)
    (hc : width c + 1 ≤ m) (hx : β • x.val = c) :
    tiltJet (ratios (affine Q 0 x) rows) M 0 x.val β 0 =
      tiltJet (ratios (still hc) rows) M c c 0 0 := by
  unfold tiltJet
  simp only [jets,affineJet,Matrix.cons_val_zero,ratios_affine rows x β hc hx,hx,zero_add,
    zero_smul,add_zero]

end Ray

section Physical
open Kpz.Profile Kpz.Profile.Scatter.Cell Kpz.Profile.Scatter
open Kpz.ThermalDefect.Slots Kpz.ThermalDefect.Slots.Rectangular
open Kpz.Profile.Scatter.RectangleModule

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  {hS : IsDefiningSU S} {site : RowIndex d}
  {D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)}
  {F : PhysicalFamily (square D hS (rank_bound site)) site} {T : Fusion.AtomTable}
  {m : ℕ} [NeZero m] {c : Flows} {hc : Periodic.width c + 1 ≤ m}
  {g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1} {v : Fin n → ℝ}
  {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {ρ : C(Ω,ℂ) →⋆ₐ[ℂ] (g.form.H →L[ℂ] g.form.H)}

/-- The point of the coefficient space given by the flows of the rows. -/
abbrev point (hc : Periodic.width c + 1 ≤ m) : Coeff m := ⟨c,mem_coefficients.mpr hc⟩

/-- The time weight of the physical rows along the ray in the direction `c`, at the inverse
temperature `β`. -/
abbrev timeWeight (F : PhysicalFamily (square D hS (rank_bound site)) site) (T : Fusion.AtomTable)
    (hc : Periodic.width c + 1 ≤ m) (β : ℝ) : Fusion.Family d :=
  dividedTilt (ratios (affine (square D hS (rank_bound site)) 0 (point hc)) F.rows)
    (Fusion.siteSource site T (fun _ _ => 0)) c β

/-- The kernel identity and the weight law of the frequency of the flow `c` at the inverse
temperature `β`, with the weight of the vertical channel of the fusion limit. The rows are those
of the flow `β c` at Gibbs parameter one. -/
theorem time_chart (hF : Canonical hS D F) (hT : F.spectrum T) (hc : Periodic.width c + 1 ≤ m)
    (β : ℝ) (hb : Periodic.width (β • c) + 1 ≤ m) :
    KernelIdentity site (Rows.tiltWeight F T hb) (timeWeight F T hc β) c 1 ∧
    WeightLaw (Rows.tiltWeight F T hb) (timeWeight F T hc β) 1
      (ThermalPressure.timeFactor site (square D hS (rank_bound site)) (factor d) (point hc) β :
        ℂ) := by
  have h := charts hS D F hF
  have ht := probe_trace (hS := hS) (D := D) (F := F)
  have hk := chart_time_kernel h ht hT.sourceModel hT.siteLaw (point hc) β
  have hw := (chart_evolution h ht hT.sourceModel hT.siteLaw (point hc) β).1
  have hP : mixedWeight (tiltJet (ratios (affine (square D hS (rank_bound site)) 0 (point hc))
      F.rows) (Fusion.siteSource site T (fun _ _ => 0)) 0 (point hc).val β 0) =
      Rows.tiltWeight F T hb := by
    rw [tilt_affine F.rows _ (point hc) β hb rfl]
  simp only at hk hw
  rw [hP] at hk hw
  exact ⟨hk,hw⟩

/-- A weight that resolves the frequency of the flow `κ` in the Gibbs state of the flow `c` at
parameter one. The number `J` is its leading coefficient, which will be the factor of the time
coordinate. -/
structure TimeWeight (F : PhysicalFamily (square D hS (rank_bound site)) site)
    (T : Fusion.AtomTable) (hc : Periodic.width c + 1 ≤ m) (κ : Flows) where
  W : Fusion.Family d
  J : ℝ
  kernel : KernelIdentity site (Rows.tiltWeight F T hc) W κ 1
  law : WeightLaw (Rows.tiltWeight F T hc) W 1 (J : ℂ)

/-- The weight for the flow `c` in its Gibbs state at the inverse temperature `β`. -/
def gibbsWeight (hF : Canonical hS D F) (hT : F.spectrum T) (hc : Periodic.width c + 1 ≤ m)
    (β : ℝ) (hb : Periodic.width (β • c) + 1 ≤ m) : TimeWeight F T hb c where
  W := timeWeight F T hc β
  J := ThermalPressure.timeFactor site (square D hS (rank_bound site)) (factor d) (point hc) β
  kernel := (time_chart hF hT hc β hb).1
  law := (time_chart hF hT hc β hb).2

variable {κ : Flows}

omit [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [BorelSpace Ω] in
/-- The resolution of the time frequency of the thermal rows on any window with a sine
comparison. The constants depend only on the rows and on the cutoff. -/
theorem time_resolution (ϑ : TimeWeight F T hc κ) (C : Cutoff) :
    ∃ E A U K : ℝ, 0 ≤ E ∧ 0 ≤ A ∧ 0 < U ∧ 0 ≤ K ∧
      (∀ M : ℝ, 2 ≤ M → BandBound M U 1 (bandDensity (Rows.tiltWeight F T hc)
        ϑ.W 1 C M)) ∧
      ∀ {μ : Measure Ω} [IsFiniteMeasure μ] {G : RowIndex d → Ω → ℂ → ℂ}
        {M R Dw Tap B L δ ε : ℝ},
      RowSum.Window μ G M R Dw Tap B → Fusion.width site ≤ M → 2 ≤ M → 1 ≤ L → (2/L)*B ≤ Dw^2 →
      0 < δ → RowSum.SineComparison μ G site κ (Rows.tiltWeight F T hc) ϑ.W 1 C M
        Tap δ ε → ∀ m : ℕ,
      Integrable (RowSum.deviation G site κ (Rows.tiltWeight F T hc) ϑ.W 1 C M) μ ∧
      (∫ w, |RowSum.deviation G site κ (Rows.tiltWeight F T hc) ϑ.W 1 C M w| ∂μ) ≤
        RowSum.resolutionPrice μ site κ M A E K Dw Tap B L U δ ε
          ϑ.J
          1 m := by
  have hk := ϑ.kernel
  have hw := ϑ.law
  obtain ⟨E,hE,hres⟩ := RowSum.resolution (Ω := Ω) hk hw
  obtain ⟨A,hA⟩ := RowSum.shape hw
  obtain ⟨U,hU,hb⟩ := hw.envelope C
  obtain ⟨K,hK⟩ := RowSum.mask_step C
  refine ⟨E,A,U,K,hE,hA.nonneg,hU,hK.1,fun M hM => (hb M hM).1,?_⟩
  intro μ _ G M R Dw Tap B L δ ε hwin hsite hM hL hB hδ hs m
  exact hres hA hwin hK hsite hM hL hB hU.le (hb M hM).1 hδ hs m

namespace Rows
variable (X : FamilyRows hS D F hc g v) (hv : v ≠ 0)

open SineSymbol Riemann Joint in
/-- The resolution of the time frequency of the thermal rows, for the spectral law localized
in momentum by a hat: the mean deviation of the time frequency from its band approximation is
bounded by the price of the resolution, with the sine comparison of the fusion limit. -/
theorem thermal_resolution (hF : Canonical hS D F) (hT : F.spectrum T) (ϑ : TimeWeight F T hc κ)
    (he : ‖cellCharge hS D hc g v‖ = 1) (C : Cutoff) :
    ∃ E₀ A₀ U₀ K₀ Cr δr Cs : ℝ, 0 ≤ E₀ ∧ 0 ≤ A₀ ∧ 0 < U₀ ∧ 0 ≤ K₀ ∧ 0 < δr ∧ 0 ≤ Cr ∧ 0 ≤ Cs ∧
    ∀ (_ : DoubleRows hS D (registers F) hc g v)
      (A : Model g.equilibrium (X.family hv).operators ρ)
      (Dt : Transform ρ (cellCharge hS D hc g v))
      {M R Dw Tap B L Tw Bw Δ h δ k₀ hψ : ℝ} {K Lh rr : ℕ},
      RowSum.Window ((cyclicLaw ρ (cellCharge hS D hc g v)).withDensity
          (fun w => A.bump k₀ hψ w)) (fun j => (RowFamily.extend A Dt j).F) M R Dw Tap B →
      Fusion.width site ≤ M → 2 ≤ M → 1 ≤ L → (2/L)*B ≤ Dw^2 →
      (∀ i, RegularRow (cyclicLaw ρ (cellCharge hS D hc g v)) (RowFamily.extend A Dt i).F) →
      (∀ i ∈ rowSupport d M,
        PhaseEnergy (cyclicLaw ρ (cellCharge hS D hc g v)) (RowFamily.extend A Dt i).F Tw Bw) →
      site ∈ rowSupport d M → 1/2 ≤ Tw → 0 < h →
      Frequency.order κ 1 * h ≤ PhaseEnergy.jetRadius (Frequency.order κ 1 + 1) → 0 ≤ Δ →
      0 < δ → (∀ i ∈ rowSupport d M, ∀ k ∈ Finset.range (2*K),
        |δ⁻¹ * cell (bandDensity (tiltWeight F T hc) ϑ.W 1 C M) Δ K i k| ≤ 1) →
      0 < hψ → hψ ≤ Real.pi →
      ThermalTransport.Supported (spinDensity (cellSpin ((spin hS D).act v) m)) rr →
      1/2 < Tap → Tap < 1 →
      1 - Tap ≤ δr / (1 + sumBound (hS:=hS) (D:=D) (hc:=hc) (v:=v) Cs M
        (wordBound κ 1 h δ⁻¹ + (rowSupport d M).card * (2*K)) (rr + Lh)
        (Real.exp (δ⁻¹ * ∑ i ∈ rowSupport d M, ∑ k ∈ Finset.range (2*K),
            |cell (bandDensity (tiltWeight F T hc) ϑ.W 1 C M) Δ K i k|) *
          max 1 ‖spinDensity (cellSpin ((spin hS D).act v) m)‖ *
          ∑ n ∈ Finset.Icc (-(Lh:ℤ)) Lh,
            ‖(hatCoeff hψ n : ℂ) * conj (fourier n (k₀ : AddCircle (2*Real.pi)))‖))^2 →
      ∀ j : ℕ,
      Integrable (RowSum.deviation (fun j => (RowFamily.extend A Dt j).F) site κ (tiltWeight F T hc)
          ϑ.W 1 C M)
          ((cyclicLaw ρ (cellCharge hS D hc g v)).withDensity (fun w => A.bump k₀ hψ w)) ∧
      (∫ w, |RowSum.deviation (fun j => (RowFamily.extend A Dt j).F) site κ (tiltWeight F T hc)
          ϑ.W 1 C M w|
          ∂(cyclicLaw ρ (cellCharge hS D hc g v)).withDensity (fun w => A.bump k₀ hψ w)) ≤
        RowSum.resolutionPrice ((cyclicLaw ρ (cellCharge hS D hc g v)).withDensity
            (fun w => A.bump k₀ hψ w)) site κ M A₀ E₀ K₀ Dw Tap B L U₀ δ
          ((∑ i ∈ rowSupport d M, ∫ x, |RowSum.g ϑ.W 1 i x * (1+|x|)|) *
            (2 * Real.sqrt (4 * bound (cyclicLaw ρ (cellCharge hS D hc g v)) κ 1
                (bandDensity (tiltWeight F T hc) ϑ.W 1 C M) M Bw Δ K h δ⁻¹ +
                2 * (2 / (Real.pi * hψ) * ((4:ℝ)/((Lh:ℝ)+1)))^2) +
              Cr * (2 + Real.sqrt (4 * bound (cyclicLaw ρ (cellCharge hS D hc g v)) κ 1
                (bandDensity (tiltWeight F T hc) ϑ.W 1 C M) M Bw Δ K h δ⁻¹ +
                2 * (2 / (Real.pi * hψ) * ((4:ℝ)/((Lh:ℝ)+1)))^2)) *
              (1 + sumBound (hS:=hS) (D:=D) (hc:=hc) (v:=v) Cs M
                (wordBound κ 1 h δ⁻¹ + (rowSupport d M).card * (2*K)) (rr + Lh)
                (Real.exp (δ⁻¹ * ∑ i ∈ rowSupport d M, ∑ k ∈ Finset.range (2*K),
                    |cell (bandDensity (tiltWeight F T hc) ϑ.W 1 C M) Δ K i k|) *
                  max 1 ‖spinDensity (cellSpin ((spin hS D).act v) m)‖ *
                  ∑ n ∈ Finset.Icc (-(Lh:ℤ)) Lh,
                    ‖(hatCoeff hψ n : ℂ) * conj (fourier n (k₀ : AddCircle (2*Real.pi)))‖))^2 *
              (1 - Tap)))
          ϑ.J
          1 j := by
  have hw := ϑ.law
  obtain ⟨E₀,A₀,U₀,K₀,hE₀,hA₀,hU₀,hK₀,hband,hres⟩ := time_resolution (Ω := Ω) ϑ C
  obtain ⟨Cr,δr,Cs,hδr,hCr,hCs,hsine⟩ := X.sine_comparison (Ω := Ω) (ρ := ρ) hv hF hT he hw
  refine ⟨E₀,A₀,U₀,K₀,Cr,δr,Cs,hE₀,hA₀,hU₀,hK₀,hδr,hCr,hCs,?_⟩
  intro Y A Dt M R Dw Tap B L Tw Bw Δ h δ k₀ hψ K Lh rr hwin hsite hM hL hB hreg hE hs' hTw hh
    hK hΔ hδ hs hψ₀ hψπ hrr hT₁ hT₂ hT₃ j
  have hsc := hsine Y A Dt C (U := U₀) (q := 1) hreg hE hs' hTw (hband M hM) hM hU₀.le le_rfl hh
    hK hΔ hδ hs hψ₀ hψπ hrr hT₁ hT₂ hT₃
  let : IsProbabilityMeasure (cyclicLaw ρ (cellCharge hS D hc g v)) :=
    cyclicLaw_probability _ _ he
  let : IsFiniteMeasure ((cyclicLaw ρ (cellCharge hS D hc g v)).withDensity
      (fun w => (A.bump k₀ hψ w : ℝ≥0∞))) :=
    isFiniteMeasure_of_le _ (withDensity_le_self fun w => by
      exact_mod_cast A.bump_le_one hψ₀ w)
  exact hres hwin hsite hM hL hB hδ hsc j

end Rows

end Physical

end Kpz.ThermalPressure.Kernel
