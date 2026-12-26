import Kpz.ThermalPressure.JointSample
import Kpz.Profile.LimitPhysicalInputs

/-!
# The averaged thermal cost and the classical profile

The Poisson lists of the tracial proof depend only on the coefficients of the
band approximation. In the thermal state their average cost is a spectral
integral, and by the comparison of single samples it converges to the
classical profile, with an explicit rate.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalState.Fusion Kpz.ThermalDefect.Slots Kpz.Profile
open Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile.Scatter Kpz.ThermalCurrent.Laurent
open Kpz.Profile.Scatter.RectangleModule Kpz.Profile.Scatter.Cell MeasureTheory
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ThermalPressure

namespace RowSum
variable {d : ℕ} {Ω : Type*}

/-- The phase of the joint sampling law at the scales `N`, `N²` and `N³`. -/
def jointPhase (G : RowIndex d → Ω → ℂ → ℂ) (C : Cutoff) (M N x t : ℝ) : Ω → ℝ :=
  Cut.weighted (rowMeasure d) (fun z => rowWeight C M N x t z.1 z.2) (angle G)

/-- The loss of the joint sampling law. -/
def jointLoss (G : RowIndex d → Ω → ℂ → ℂ) (C : Cutoff) (M N x t : ℝ) : Ω → ℝ :=
  Cut.weighted (rowMeasure d) (fun z => |rowWeight C M N x t z.1 z.2|) (lossAt G)

end RowSum

namespace Kernel
open Joint

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  {hS : IsDefiningSU S} {site : RowIndex d}
  {D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)} {m : ℕ} [NeZero m] {c : Flows} {hc : Periodic.width c + 1 ≤ m}
  {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [MeasurableSpace Ω]
  [BorelSpace Ω]

/-- The rows over a rectangular site with exterior registers, as a family on the spectrum. -/
def ExteriorRows.family {g : GibbsLimit ((square D hS
      (rank_bound site)).cellEnergy hc) 1} {v : Fin n → ℝ}
    (X : ExteriorRows hS D hc g v) (hv : v ≠ 0) :
    RowFamily g.equilibrium (cellCharge hS D hc g v) d := X.rows.family hv

lemma average_arith {D U N δ : ℝ} (hD : 1 ≤ D) (hU : 1 ≤ U) (hN : 0 < N) :
    D/N^(δ/2) * (momentConstant (14+4)+3) * (1+D*U^6)^(14+4) ≤
      listConstant 14 D * U^(6*(14+4)) * N^(-(δ/2)) := by
  have hH : (0:ℝ) < N^(δ/2) := Real.rpow_pos_of_pos hN _
  have hU₀ : 0 < U := by linarith
  have hD₀ : 0 < D := by linarith
  have hmc : 0 ≤ momentConstant (14+4) := by unfold momentConstant; positivity
  have hDU : 1 ≤ D*U^6 := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hU)
  calc _ ≤ D/N^(δ/2) * (momentConstant (14+4)+3) * (2*D*U^6)^(14+4) := by
        gcongr
        linarith
    _ = _ := by
        rw [mul_pow (2*D),← pow_mul,Real.rpow_neg hN.le]
        unfold listConstant
        ring

variable (hS D hc) in
/-- **The averaged thermal cost.** The spectral average of the damped cosine formed with the
band approximation at the cutoff scale `εN` is the classical profile, up to an explicit error. -/
theorem averaged_cost [NeZero (d-1)] {C : Cutoff} {B : ℝ} (hb : UniformBounds C d B) (v : Fin n → ℝ)
    (hv : v ≠ 0) :
    ∃ (a : ℕ) (δ K : ℝ), 0 < δ ∧ 0 < K ∧ ∀ᶠ N : ℝ in atTop, ∀ ε : ℝ, 0 < ε → ε < 1/4 →
      4/ε ≤ N^δ → ∀ x t : ℝ, ∀ (g : GibbsLimit ((square D hS
        (rank_bound site)).cellEnergy hc) 1)
      (X : ExteriorRows hS D hc g v) {ρ : C(Ω,ℂ) →⋆ₐ[ℂ] (g.form.H →L[ℂ] g.form.H)}
      (A : Model g.equilibrium (X.family hv).operators ρ)
      (Dt : Transform ρ (cellCharge hS D hc g v)) {G : RowIndex d → Ω → ℂ → ℂ},
      RowModel A G → ‖cellCharge hS D hc g v‖ = 1 →
      Integrable (fun w => (1 - Real.exp (-RowSum.jointLoss G C (ε*N) N x t w) *
          Real.cos (RowSum.jointPhase G C (ε*N) N x t w)) / ‖A.delta w‖^2)
        (cyclicLaw ρ (cellCharge hS D hc g v)) ∧
      |(∫ w, (1 - Real.exp (-RowSum.jointLoss G C (ε*N) N x t w) *
          Real.cos (RowSum.jointPhase G C (ε*N) N x t w)) / ‖A.delta w‖^2
            ∂cyclicLaw ρ (cellCharge hS D hc g v)) / N^2 -
          Cell.profile (S.V.act (Real.sqrt 2 • v)) C hb.one ε x t| ≤
        K * ((1+|x|+|t|)/ε)^a * N^(-(δ/2)) := by
  obtain ⟨Q,hQ⟩ : ∃ Q, Q = S.V.act (Real.sqrt 2 • v) := ⟨_,rfl⟩
  obtain ⟨C₁,hC₁,hsample⟩ := sample_cost hS D hc v hv
  obtain ⟨C₂,hC₂,hcrude⟩ := sample_crude hS D hc v hv
  obtain ⟨δ,hδ,_,hscale⟩ := separation_exponent (c := 1/6) (by norm_num) 15
  have hB := hb.one
  obtain ⟨E,hD⟩ : ∃ E : ℝ, E = max 1 (max (16*d*B) (max C₁ (max C₂ (probeWeight Q^2/2)))) :=
    ⟨_,rfl⟩
  have h₁ : 1 ≤ E := hD ▸ le_max_left _ _
  have h₂ : 16*d*B ≤ E := hD ▸ (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : C₁ ≤ E := hD ▸ (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h₄ : C₂ ≤ E := hD ▸ (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have h₅ : probeWeight Q^2/2 ≤ E := hD ▸ (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have hlc : 0 < listConstant 14 E := by unfold listConstant momentConstant; positivity
  refine ⟨6*(14+4),δ,listConstant 14 E,hδ,hlc,?_⟩
  filter_upwards [hscale,eventually_ge_atTop (1:ℝ)] with N hscale hn
  intro ε hε hu hl x t g X ρ A Dt G hG he
  obtain ⟨hR,hRN,hscale⟩ := hscale
  have hN : 0 < N := by linarith
  have hR₀ : 0 < N^δ := by linarith
  have hm : 4 ≤ ε*N := by
    have := (div_le_iff₀ hε).mp hl
    nlinarith
  have hw : Cell.Window C d B ε N := ⟨hb,NeZero.one_le,hε,hu,by positivity,hm⟩
  obtain ⟨w,hws⟩ : ∃ w : CoupledDistribution (Cell.Mark d) Q (Cell.profile Q C hb.one) 6 E N ε
      (N^δ) x t, w.Samples C :=
    ⟨hw.distribution Q hR₀ h₂ x t,hw.samples Q hR₀ h₂ x t⟩
  have hvm : Measurable fun y => N * (w.l y).v := measurable_const.mul w.marks.rapidity
  obtain ⟨hfm,havg,hint⟩ := average_distance (F := X.family hv) (r := w.r) (ν := w.ν) A Dt he
    (g.embed_local _) hG w.quantum w.index hvm (P := w.P) (fun y hy => w.idx_sign y hy)
  have hsp (s) : sampledSpin (X.family hv) w.A w.P w.idx (fun y => N * (w.l y).v) s =
      sampleSpin X w s := rfl
  simp only [hsp] at hfm havg hint
  have hbi : Integrable (fun z => rowWeight C (ε*N) N x t z.1 z.2) (rowMeasure d) :=
    rowWeight_integrable hb hm N x t
  have hdc : Joint.dampedCost A G w.A w.idx (fun y => N * (w.l y).v) w.r w.ν = fun z =>
      (1 - Real.exp (-RowSum.jointLoss G C (ε*N) N x t z) *
        Real.cos (RowSum.jointPhase G C (ε*N) N x t z)) / ‖A.delta z‖^2 := by
    funext z
    obtain ⟨h₆,h₇⟩ := RowSum.sampled_exponent hG.unit hG.measurable
      w.quantum w.index hvm hbi hws z
    rw [Joint.dampedCost,h₆,h₇]
    rfl
  rw [hdc] at havg hint
  have hcr : ∀ s, |‖sampleSpin X w s‖^2/2/N^2| ≤ E*(1+(s.1:ℝ))^2 := fun s => by
    rw [abs_of_nonneg (by positivity)]
    exact (hcrude g X w hN s).trans (mul_le_mul_of_nonneg_right h₄ (sq_nonneg _))
  have hfi : Integrable (fun s => ‖sampleSpin X w s‖^2/2/N^2) (sampleLaw w.r w.ν) :=
    integrable_sample_cost ((hfm.div_const 2).div_const _).aemeasurable (ae_of_all _ hcr)
  have hfi' : Integrable (fun s => ‖sampleSpin X w s‖^2) (sampleLaw w.r w.ν) := by
    refine (hfi.mul_const (2*N^2)).congr (ae_of_all _ fun s => ?_)
    field_simp
  refine ⟨hint hfi',?_⟩
  rw [← havg,← integral_div,← hQ,w.classical_law]
  obtain ⟨U,hU⟩ : ∃ U, U = (1+|x|+|t|)/ε := ⟨_,rfl⟩
  have hU₁ : 1 ≤ U := by
    rw [hU]
    exact (one_le_div hε).mpr (by linarith [abs_nonneg x,abs_nonneg t])
  have hH : (0:ℝ) < N^(δ/2) := Real.rpow_pos_of_pos hN _
  refine (w.marks.average (zero_lt_one.trans_le hR) (by linarith)
    (one_le_mul_of_one_le_of_one_le h₁ (one_le_pow₀ (hU ▸ hU₁)))
    (H := N^(δ/2)) hH (by rw [← Real.rpow_mul_natCast hN.le]; norm_num)
    (zero_lt_one.trans_le h₁) ((hfm.div_const 2).div_const _).aemeasurable
    (measurable_classicalSample w.active w.sign w.heights w.marks.rapidity w.widths
      Q).aemeasurable
    (ae_of_all _ hcr) (ae_of_all _ fun s => ?_) (p := 14) (ae_of_all _ fun s hs => ?_)).trans ?_
  · exact classicalSample_size s h₅ (fun i => w.small _)
  · refine (hsample g X w hQ hε hu hl hRN s hs).trans ?_
    have hs' : (N^δ)^15 * N^(-(1:ℝ)/6) ≤ (N^(δ/2))⁻¹ := by
      rw [show (-(1:ℝ)/6) = -(1/6) by ring]; exact hscale
    have hD₀ : 0 ≤ E*(1+(s.1:ℝ))^14 := by positivity
    calc _ ≤ E*(1+(s.1:ℝ))^14*((N^δ)^15 * N^(-(1:ℝ)/6)) := by gcongr
      _ ≤ E*(1+(s.1:ℝ))^14*(N^(δ/2))⁻¹ := mul_le_mul_of_nonneg_left hs' hD₀
      _ = _ := (div_eq_mul_inv _ _).symm
  · rw [← hU]
    exact average_arith h₁ hU₁ hN

end Kernel
end Kpz.ThermalPressure
