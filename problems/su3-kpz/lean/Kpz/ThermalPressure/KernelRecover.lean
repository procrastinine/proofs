import Kpz.ThermalPressure.KernelTime
import Kpz.ThermalPressure.KernelExterior
import Kpz.ThermalPressure.GapPair
import Kpz.ThermalPressure.JointHat

/-!
# Resolution of the time frequency at a site

Over a rectangular site the rows have all the estimates of the cutoff argument.
Over the arc of a momentum hat they give a window for
the spectral law of the charge, and the window passes to the law weighted by
the hat. Together with the sine comparison of the fusion limit this resolves
the time frequency of the thermal rows: the mean deviation from its band
approximation, weighted by the hat, is bounded by the price of the resolution.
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

section Site

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  {hS : IsDefiningSU S} {site : RowIndex d}
  {D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)} {m : ℕ} [NeZero m]
  {c κ : Flows} {hc : Periodic.width c + 1 ≤ m}
  {F : PhysicalFamily (square D hS (rank_bound site)) site}
  {g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1}
  {v : Fin n → ℝ} {T : Fusion.AtomTable}
  {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {ρ : C(Ω,ℂ) →⋆ₐ[ℂ] (g.form.H →L[ℂ] g.form.H)}

open Joint Joint.RowFamily HalfLine in
/-- The rows over a rectangular site have a window for the spectral law
of the charge with any weight between zero and one that vanishes almost everywhere off an arc of
momenta of half width at most one. -/
theorem arc_window (X : FamilyRows hS D F hc g v)
    (hv : v ≠ 0)
    (hR : DoubleRows.Separated (registers F) S v)
    (he : ‖cellCharge hS D hc g v‖ = 1) :
    ∃ J Z : ℝ, 1 ≤ J ∧ 0 ≤ Z ∧ ∃ p : ℕ,
    ∀ (A : Model g.equilibrium (X.family hv).operators ρ)
      (Dt : Transform ρ (cellCharge hS D hc g v)) {ψ : Ω → ℝ≥0∞}
      {k₀ hψ T M r L : ℝ}, (∀ w, ψ w ≤ 1) →
      (∀ᵐ w ∂cyclicLaw ρ (cellCharge hS D hc g v),
        w ∉ A.hatSet k₀ hψ → ψ w = 0) →
      0 < hψ → hψ ≤ 1 → 1 ≤ M → 1/2 ≤ T → T < 1 → 1 ≤ r →
      1 ≤ (‖(k₀ : AddCircle (2*Real.pi))‖ + hψ)^2*r^2 →
      1 ≤ hψ*(‖(k₀ : AddCircle (2*Real.pi))‖ + hψ)^2*r^3 →
      256*J*r ≤ L →
      Continuation.apertureCost Z p (3*M) T +
        32*hψ*waveMass g.equilibrium (cellCharge hS D hc g v) ≤ hψ*L →
      Continuation.apertureCost Z p (3*M) T +
        32*hψ*waveMass g.equilibrium (cellCharge hS D hc g v) ≤
          hψ*(‖(k₀ : AddCircle (2*Real.pi))‖ + hψ)^2*L →
      RowSum.Window ((cyclicLaw ρ (cellCharge hS D hc g v)).withDensity ψ)
          (fun i => (extend A Dt i).F) M r
        (Joint.rate hψ (‖(k₀ : AddCircle (2*Real.pi))‖ + hψ) (HalfLine.budget (4*J) L)) T
        (Continuation.apertureCost Z p (3*M) T) ∧
      (2/L)*Continuation.apertureCost Z p (3*M) T ≤
        (Joint.rate hψ (‖(k₀ : AddCircle (2*Real.pi))‖ + hψ) (HalfLine.budget (4*J) L))^2 := by
  have hG := pair_gap (m := m) hS D (registers F) site.1.pos
  obtain ⟨Y,C,hY,hL⟩ := left_rows X hv hG hR
  obtain ⟨J,Z,hJ,hZ,p,hw⟩ := hL.window (X := Ω) (ρ := ρ) he (g.embed_local _) hY
  refine ⟨J,Z,hJ,hZ,p,?_⟩
  intro A Dt ψ k₀ hψ T M r L hone hzero hψ₀ hψ₁ hM hT hT' hr h₁ h₂ h₃ h₄ h₅
  have hI := A.hat_arc (k₀ := k₀) hψ₀ hψ₁
  obtain ⟨hwin,hB⟩ := hw A Dt hI hM hT hT' hr h₁ h₂ h₃ h₄ h₅
  let : IsProbabilityMeasure (cyclicLaw ρ (cellCharge hS D hc g v)) :=
    cyclicLaw_probability _ _ he
  have hB₁ : 1 ≤ Continuation.apertureCost Z p (3*M) T := by
    have h₀ : 0 < 1-T := by linarith
    unfold Continuation.apertureCost
    exact le_add_of_nonneg_right (by positivity)
  have hs : MeasurableSet (A.hatSet k₀ hψ) := (A.hat_arc hψ₀ hψ₁).measurable
  have hae : ψ =ᵐ[cyclicLaw ρ (cellCharge hS D hc g v)]
      (A.hatSet k₀ hψ).indicator ψ := by
    filter_upwards [hzero] with w hw
    by_cases h : w ∈ A.hatSet k₀ hψ
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h,hw h]
  rw [withDensity_congr_ae hae]
  exact ⟨hwin.mono (withDensity_le_restrict hs
    (fun w => (Set.indicator_le_self _ _ w).trans (hone w))
    (fun w hw => Set.indicator_of_notMem hw _)) hB₁,hB⟩

open Joint Joint.RowFamily HalfLine in
/-- The rows over a rectangular site have a window for the spectral law
of the charge weighted by any momentum hat of half width at most one. -/
theorem hat_window (X : FamilyRows hS D F hc g v)
    (hv : v ≠ 0)
    (hR : DoubleRows.Separated (registers F) S v)
    (he : ‖cellCharge hS D hc g v‖ = 1) :
    ∃ J Z : ℝ, 1 ≤ J ∧ 0 ≤ Z ∧ ∃ p : ℕ,
    ∀ (A : Model g.equilibrium (X.family hv).operators ρ)
      (Dt : Transform ρ (cellCharge hS D hc g v)) {k₀ hψ T M r L : ℝ},
      0 < hψ → hψ ≤ 1 → 1 ≤ M → 1/2 ≤ T → T < 1 → 1 ≤ r →
      1 ≤ (‖(k₀ : AddCircle (2*Real.pi))‖ + hψ)^2*r^2 →
      1 ≤ hψ*(‖(k₀ : AddCircle (2*Real.pi))‖ + hψ)^2*r^3 →
      256*J*r ≤ L →
      Continuation.apertureCost Z p (3*M) T +
        32*hψ*waveMass g.equilibrium (cellCharge hS D hc g v) ≤ hψ*L →
      Continuation.apertureCost Z p (3*M) T +
        32*hψ*waveMass g.equilibrium (cellCharge hS D hc g v) ≤
          hψ*(‖(k₀ : AddCircle (2*Real.pi))‖ + hψ)^2*L →
      RowSum.Window ((cyclicLaw ρ (cellCharge hS D hc g v)).withDensity
          (fun w => A.bump k₀ hψ w)) (fun i => (extend A Dt i).F) M r
        (Joint.rate hψ (‖(k₀ : AddCircle (2*Real.pi))‖ + hψ) (HalfLine.budget (4*J) L)) T
        (Continuation.apertureCost Z p (3*M) T) ∧
      (2/L)*Continuation.apertureCost Z p (3*M) T ≤
        (Joint.rate hψ (‖(k₀ : AddCircle (2*Real.pi))‖ + hψ) (HalfLine.budget (4*J) L))^2 := by
  obtain ⟨J,Z,hJ,hZ,p,hw⟩ := arc_window (ρ := ρ) X hv hR he
  refine ⟨J,Z,hJ,hZ,p,fun A Dt k₀ hψ T M r L hψ₀ => ?_⟩
  exact hw A Dt (fun w => by exact_mod_cast A.bump_le_one hψ₀ w)
    (ae_of_all _ fun w hw => A.bump_zero hψ₀ hw) hψ₀

open SineSymbol Riemann Joint Joint.RowFamily HalfLine in
/-- The resolution of the time frequency of the thermal rows over a rectangular site,
weighted by a momentum hat. All hypotheses are conditions on the parameters. -/
theorem site_resolution (hF : Canonical hS D F) (hT : F.spectrum T)
    (ϑ : TimeWeight F T hc κ)
    (X : FamilyRows hS D F hc g v) (hv : v ≠ 0)
    (hR : DoubleRows.Separated (registers F) S v)
    (he : ‖cellCharge hS D hc g v‖ = 1) (C : Cutoff) :
    ∃ E₀ A₀ U₀ K₀ Cr δr Cs J Z Cu : ℝ, ∃ p pu : ℕ, 0 ≤ E₀ ∧ 0 ≤ A₀ ∧ 0 < U₀ ∧ 0 ≤ K₀ ∧
    0 < δr ∧ 0 ≤ Cr ∧ 0 ≤ Cs ∧ 1 ≤ J ∧ 0 ≤ Z ∧ 0 ≤ Cu ∧
    ∀ (A : Model g.equilibrium (X.family hv).operators ρ) (Dt : Transform ρ (cellCharge hS D hc g v))
      {k₀ hψ Tap M r L Δ h δ : ℝ} {K Lh rr : ℕ},
      0 < hψ → hψ ≤ 1 → 2 ≤ M → Fusion.width site ≤ M → 1/2 < Tap → Tap < 1 → 1 ≤ r →
      1 ≤ (‖(k₀ : AddCircle (2*Real.pi))‖ + hψ)^2*r^2 →
      1 ≤ hψ*(‖(k₀ : AddCircle (2*Real.pi))‖ + hψ)^2*r^3 →
      256*J*r ≤ L →
      Continuation.apertureCost Z p (3*M) Tap +
        32*hψ*waveMass g.equilibrium (cellCharge hS D hc g v) ≤ hψ*L →
      Continuation.apertureCost Z p (3*M) Tap +
        32*hψ*waveMass g.equilibrium (cellCharge hS D hc g v) ≤
          hψ*(‖(k₀ : AddCircle (2*Real.pi))‖ + hψ)^2*L →
      0 < h → Frequency.order κ 1 * h ≤ PhaseEnergy.jetRadius (Frequency.order κ 1 + 1) →
      0 ≤ Δ → 0 < δ → (∀ i ∈ rowSupport d M, ∀ k ∈ Finset.range (2*K),
        |δ⁻¹ * cell (bandDensity (Rows.tiltWeight F T hc) ϑ.W 1 C M) Δ K i k| ≤ 1) →
      ThermalTransport.Supported (spinDensity (cellSpin ((spin hS D).act v) m)) rr →
      1 - Tap ≤ δr / (1 + Rows.sumBound (hS:=hS) (D:=D) (hc:=hc) (v:=v) Cs M
        (wordBound κ 1 h δ⁻¹ + (rowSupport d M).card * (2*K)) (rr + Lh)
        (Real.exp (δ⁻¹ * ∑ i ∈ rowSupport d M, ∑ k ∈ Finset.range (2*K),
            |cell (bandDensity (Rows.tiltWeight F T hc) ϑ.W 1 C M) Δ K i k|) *
          max 1 ‖spinDensity (cellSpin ((spin hS D).act v) m)‖ *
          ∑ n ∈ Finset.Icc (-(Lh:ℤ)) Lh,
            ‖(hatCoeff hψ n : ℂ) * conj (fourier n (k₀ : AddCircle (2*Real.pi)))‖))^2 →
      ∀ j : ℕ,
      Integrable (RowSum.deviation (fun j => (RowFamily.extend A Dt j).F) site κ (Rows.tiltWeight F T hc)
          ϑ.W 1 C M)
          ((cyclicLaw ρ (cellCharge hS D hc g v)).withDensity (fun w => A.bump k₀ hψ w)) ∧
      (∫ w, |RowSum.deviation (fun j => (RowFamily.extend A Dt j).F) site κ (Rows.tiltWeight F T hc)
          ϑ.W 1 C M w|
          ∂(cyclicLaw ρ (cellCharge hS D hc g v)).withDensity (fun w => A.bump k₀ hψ w)) ≤
        RowSum.resolutionPrice ((cyclicLaw ρ (cellCharge hS D hc g v)).withDensity
            (fun w => A.bump k₀ hψ w)) site κ M A₀ E₀ K₀
          (Joint.rate hψ (‖(k₀ : AddCircle (2*Real.pi))‖ + hψ) (HalfLine.budget (4*J) L)) Tap
          (Continuation.apertureCost Z p (3*M) Tap) L U₀ δ
          ((∑ i ∈ rowSupport d M, ∫ x, |RowSum.g ϑ.W 1 i x * (1+|x|)|) *
            (2 * Real.sqrt (4 * bound (cyclicLaw ρ (cellCharge hS D hc g v)) κ 1
                (bandDensity (Rows.tiltWeight F T hc) ϑ.W 1 C M) M
                (Continuation.apertureCost Cu pu (3*M) (1/2)) Δ K h δ⁻¹ +
                2 * (2 / (Real.pi * hψ) * ((4:ℝ)/((Lh:ℝ)+1)))^2) +
              Cr * (2 + Real.sqrt (4 * bound (cyclicLaw ρ (cellCharge hS D hc g v)) κ 1
                (bandDensity (Rows.tiltWeight F T hc) ϑ.W 1 C M) M
                (Continuation.apertureCost Cu pu (3*M) (1/2)) Δ K h δ⁻¹ +
                2 * (2 / (Real.pi * hψ) * ((4:ℝ)/((Lh:ℝ)+1)))^2)) *
              (1 + Rows.sumBound (hS:=hS) (D:=D) (hc:=hc) (v:=v) Cs M
                (wordBound κ 1 h δ⁻¹ + (rowSupport d M).card * (2*K)) (rr + Lh)
                (Real.exp (δ⁻¹ * ∑ i ∈ rowSupport d M, ∑ k ∈ Finset.range (2*K),
                    |cell (bandDensity (Rows.tiltWeight F T hc) ϑ.W 1 C M) Δ K i k|) *
                  max 1 ‖spinDensity (cellSpin ((spin hS D).act v) m)‖ *
                  ∑ n ∈ Finset.Icc (-(Lh:ℤ)) Lh,
                    ‖(hatCoeff hψ n : ℂ) * conj (fourier n (k₀ : AddCircle (2*Real.pi)))‖))^2 *
              (1 - Tap)))
          ϑ.J
          1 j := by
  obtain ⟨E₀,A₀,U₀,K₀,Cr,δr,Cs,hE₀,hA₀,hU₀,hK₀,hδr,hCr,hCs,hres⟩ :=
    Rows.thermal_resolution (F := F) (T := T) (hc := hc) (g := g)
      (ρ := ρ) X hv hF hT ϑ he C
  obtain ⟨J,Z,hJ,hZ,p,hwin⟩ := hat_window (ρ := ρ) X hv hR he
  obtain ⟨Cu,hCu,pu,hu⟩ := (X.family hv).uniform (ρ := ρ)
  obtain ⟨Y⟩ := double_rows (hS := hS) (D := D)
    (R := registers F) (hc := hc) (g := g) hv
  refine ⟨E₀,A₀,U₀,K₀,Cr,δr,Cs,J,Z,Cu,p,pu,hE₀,hA₀,hU₀,hK₀,hδr,hCr,hCs,hJ,hZ,hCu,?_⟩
  intro A Dt k₀ hψ Tap M r L Δ h δ K Lh rr hψ₀ hψ₁ hM hwidth hT₁ hT₂ hr h₁ h₂ h₃ h₄ h₅ hh hK hΔ hδ hs
    hrr hT₃ j
  let : IsProbabilityMeasure (cyclicLaw ρ (cellCharge hS D hc g v)) := cyclicLaw_probability _ _ he
  obtain ⟨hw,hB⟩ := hwin A Dt hψ₀ hψ₁ (by linarith) hT₁.le hT₂ hr h₁ h₂ h₃ h₄ h₅
  obtain ⟨hreg,hen⟩ := hu A Dt (le_refl (cyclicLaw ρ (cellCharge hS D hc g v)))
  have hM₁ : (1:ℝ) ≤ M := by linarith
  have hsite : site ∈ rowSupport d M := by
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_range.mpr ?_⟩
    have : ((site.2+1:ℕ):ℝ) ≤ 3*M := by
      have h : Fusion.width site = ((site.2+1:ℕ):ℝ) := by unfold Fusion.width; push_cast; ring
      linarith
    exact Nat.lt_of_succ_le (Nat.le_floor this)
  have hL : 1 ≤ L := by nlinarith
  exact hres Y A Dt hw hwidth hM hL hB hreg
    (fun i hi => hen (1/2) (3*M) (by norm_num) i (RowSum.active_bound hM₁ hi)) hsite (le_refl _) hh hK
    hΔ hδ hs hψ₀ (hψ₁.trans (by linarith [Real.pi_gt_three])) hrr hT₁ hT₂ hT₃ j

end Site

end Kpz.ThermalPressure.Kernel
