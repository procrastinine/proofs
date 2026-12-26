import Kpz.ThermalPressure.KernelMomentum
import Kpz.ThermalPressure.StaticRate
import Kpz.ThermalPressure.OriginShift

/-!
# Resolution of the site momentum

At zero rapidity the row of the shape of the site is the translation by one site, so minus its
phase is the momentum `k` conjugate to this translation. In this file `k` is compared with the
band approximation that is formed from the rows at the cutoff scale `M`: over an interval of
momenta of length `ℓ` the mean deviation is of order `D² M²`, where `D` is the largest value
of `|1 - e^(-ik)|` on the interval, up to logarithms and to an arbitrary power of the scale.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalState.Fusion Kpz.ThermalDefect.Slots Kpz.Profile
open Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile.Scatter
open Kpz.Profile.Scatter.RectangleModule Kpz.Profile.Scatter.Cell MeasureTheory
open scoped ComplexConjugate ENNReal

namespace Kpz.ThermalPressure.Kernel

section Momentum

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  {hS : IsDefiningSU S} {site : RowIndex d}
  {D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)} {m : ℕ} [NeZero m] {c : Flows} {hc : Periodic.width c + 1 ≤ m}
  {F : PhysicalFamily (square D hS (rank_bound site)) site}
  {g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1}
  {v : Fin n → ℝ} {T : Fusion.AtomTable}
  {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {ρ : C(Ω,ℂ) →⋆ₐ[ℂ] (g.form.H →L[ℂ] g.form.H)}

open Joint Joint.RowFamily in
/-- The hat in the phase of the row of the site at zero rapidity vanishes almost
everywhere off an arc of momenta of the cell translations. -/
theorem rowBump_off (X : FamilyRows hS D F hc g v)
    (hv : v ≠ 0) (A : Model g.equilibrium (X.family hv).operators ρ)
    (Dt : Transform ρ (cellCharge hS D hc g v))
    {k₀ ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᵐ w ∂cyclicLaw ρ (cellCharge hS D hc g v),
      w ∉ A.hatSet (m*k₀) (m*ℓ) →
        (A.rowBump (site,0) (-k₀) ℓ w : ℝ≥0∞) = 0 := by
  filter_upwards [site_momentum hS D X hv A Dt,
    (extend A Dt site).real 0] with w h₁ h₂ h₃
  rw [Complex.ofReal_zero] at h₂
  rw [h₂] at h₁
  exact A.rowBump_arc _ (Nat.pos_of_ne_zero (NeZero.ne m)) hℓ h₁ h₃

set_option maxHeartbeats 1000000 in
open SineSymbol Riemann Joint Joint.RowFamily HalfLine in
/-- **The resolution of the site momentum.** For an interval of momenta of
length `ℓ` between `N^(-a)` and `1/m`, about `k₀` and away from `π`, and a cutoff scale `M` at
most `N`, the mean over the interval of the deviation of the phase of the row at zero rapidity
from its band approximation is bounded by `D_I² M (1 + |J| M) (1 + log N)^14 + N^(-L)`, up to a
constant factor. Here `D_I` is the largest value of `|1 - e^(-ik)|` on the interval and `J` is the
coefficient of the leading part of the weight. -/
theorem static_interval (hF : Canonical hS D F)
    (hT : F.spectrum T)
    (X : FamilyRows hS D F hc g v) (hv : v ≠ 0)
    (h₁ : Periodic.width unitFlow + 1 ≤ m)
    (hR : DoubleRows.Separated (registers F) S v)
    (he : ‖cellCharge hS D hc g v‖ = 1)
    (C : Cutoff) (a L₀ : ℕ) :
    ∃ C₀ : ℝ, ∀ (A : Model g.equilibrium (X.family hv).operators ρ)
      (Dt : Transform ρ (cellCharge hS D hc g v))
      {N k₀ ℓ M : ℝ}, 2 ≤ N → 1 ≤ ℓ * N^a → m * ℓ ≤ 1 → |k₀| + ℓ ≤ Real.pi → 2 ≤ M →
      Fusion.width site ≤ M → M ≤ N →
      IntegrableOn (RowSum.deviation (fun j => (RowFamily.extend A Dt j).F)
          site unitFlow
          (Rows.tiltWeight F T hc)
          (flowWeight F T hc h₁) 0 C M)
        (A.rowInterval (site,0) k₀ ℓ)
        (cyclicLaw ρ (cellCharge hS D hc g v)) ∧
      (∫ w in A.rowInterval (site,0) k₀ ℓ,
          |RowSum.deviation (fun j => (RowFamily.extend A Dt j).F)
          site unitFlow
          (Rows.tiltWeight F T hc)
          (flowWeight F T hc h₁) 0 C M w|
          ∂(cyclicLaw ρ (cellCharge hS D hc g v))) / ℓ ≤
        C₀ * (chordSup k₀ ℓ ^ 2 * (M * (1 + ‖((flowFactor site D
          hS hc h₁ : ℝ) : ℂ)‖ * M)) * (1 + Real.log N)^14 + 1/N^L₀) := by
  obtain ⟨hk,hw⟩ := flow_chart (hc := hc)
    hF hT h₁
  obtain ⟨U,hU,hband⟩ := hw.envelope C
  obtain ⟨Cr,δr,Cs,hδr,hCr,hCs,hsine⟩ := Rows.static_sine
    (ρ := ρ) X hv hF hT he hw
  obtain ⟨J,Z,hJ,hZ,p,hwin⟩ := arc_window (ρ := ρ) X hv hR he
  obtain ⟨Cu,hCu,pu,hu⟩ := (X.family hv).uniform (ρ := ρ)
  obtain ⟨Y⟩ := double_rows (hS := hS) (D := D)
    (R := registers F) (hc := hc) (g := g) hv
  obtain ⟨rr₀,hrr,-⟩ := common_support
    (spinDensity (cellSpin ((spin hS D).act v) m))
    (spinDensity (cellSpin ((spin hS D).act v) m))
  obtain ⟨Rr,G₁,G₂,hRr,hG₁,hG₂,hsplit⟩ := Rows.sumBound_split
    hS D hc v
  obtain ⟨C₁,hrate⟩ := static_rate (Ω := Ω) hk hw C (Cr := Cr) (δr := δr) (Cs := Cs)
    (Rr := Rr) (G₁ := (rr₀+1)*G₁ + G₂)
    (Y := max 1 ‖spinDensity (cellSpin ((spin hS
      D).act v) m)‖) (Jw := J) (Z := Z)
    (wm := waveMass g.equilibrium (cellCharge hS D
      hc g v)) (Cu := Cu) (p := p) (pu := pu) hδr hCr hCs hRr (by positivity)
    (le_max_of_le_left zero_le_one) hJ hZ (waveMass_nonneg _ _) hCu a L₀
  have hm0 : (1:ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  refine ⟨2 * max C₁ 0 * m * (9*Real.pi^2*m^2),fun A Dt N k₀ ℓ M hN hℓN hℓ1 hkπ hM hwidth hMN => ?_⟩
  have hN1 : (1:ℝ) ≤ N := by linarith
  have hℓ0 : 0 < ℓ := by
    refine not_le.mp fun h0 => ?_
    have : ℓ * N^a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 (by positivity)
    linarith
  have hℓm : ℓ ≤ m*ℓ := le_mul_of_one_le_left hℓ0.le hm0
  have hmℓ : 0 < m*ℓ := by positivity
  let : IsProbabilityMeasure (cyclicLaw ρ (cellCharge hS
    D hc g v)) := cyclicLaw_probability _ _ he
  obtain ⟨hreg,hen⟩ := hu A Dt (le_refl (cyclicLaw ρ (cellCharge
    hS D hc g v)))
  have hM1 : (1:ℝ) ≤ M := by linarith
  have hone : ∀ w, (A.rowBump (site,0) (-k₀) ℓ w : ℝ≥0∞) ≤ 1 :=
    fun w => by exact_mod_cast A.rowBump_le_one _ hℓ0 w
  obtain ⟨σ,hσ⟩ : ∃ σ : ℝ, σ = ‖((m*k₀ : ℝ) : AddCircle (2*Real.pi))‖ + m*ℓ := ⟨_,rfl⟩
  have hmass : ((cyclicLaw ρ (cellCharge hS
      D hc g v)).withDensity
        (fun w => A.rowBump (site,0) (-k₀) ℓ w)) ≤
      cyclicLaw ρ (cellCharge hS D hc g v) := by
    refine (withDensity_mono (ae_of_all _ hone)).trans (le_of_eq ?_)
    exact withDensity_one
  have : IsFiniteMeasure ((cyclicLaw ρ (cellCharge hS
      D hc g v)).withDensity
        (fun w => A.rowBump (site,0) (-k₀) ℓ w)) :=
    isFiniteMeasure_of_le _ hmass
  have hmass₁ : ((cyclicLaw ρ (cellCharge hS
      D hc g v)).withDensity
        (fun w => A.rowBump (site,0) (-k₀) ℓ w)).real Set.univ ≤ 1 := by
    refine (ENNReal.toReal_mono (measure_ne_top _ _) (hmass Set.univ)).trans (le_of_eq ?_)
    exact probReal_univ
  obtain ⟨hint,hb⟩ := hrate
    (μ₀ := cyclicLaw ρ (cellCharge hS D hc g v))
    (μ := (cyclicLaw ρ (cellCharge hS
      D hc g v)).withDensity
        (fun w => A.rowBump (site,0) (-k₀) ℓ w))
    (G := fun j => (RowFamily.extend A Dt j).F)
    (SB := fun k Wt => Rows.sumBound (hS:=hS) (D:=D)
      (hc:=hc) (v:=v) Cs M k rr₀ Wt)
    (h' := ℓ) (hψ := m*ℓ) (σ := σ) hmass₁ hN hℓN hℓm hℓ1
    (by rw [hσ]; linarith [norm_nonneg ((m*k₀ : ℝ) : AddCircle (2*Real.pi))]) hM hwidth hMN
    (fun k Wt hWt => ⟨Rows.sumBound_nonneg (hS:=hS)
      (D:=D) (hc:=hc) (v:=v) hCs (by linarith) hWt,hsplit Cs M k rr₀ Wt⟩)
    (fun {T r L} hT₁ hT₂ hr c₁ c₂ c₃ c₄ c₅ => by
      rw [hσ] at c₁ c₂ c₅ ⊢
      exact hwin A Dt hone (rowBump_off X hv A Dt hℓ0) hmℓ hℓ1 hM1 hT₁ hT₂ hr c₁ c₂ c₃ c₄ c₅)
    (fun {Δ δ Tap K L} hΔ hδ hs hL hT₁ hT₂ hT₃ => by
      refine hsine Y A Dt C hreg
        (fun i hi => hen (1/2) (3*M) (by norm_num) i (RowSum.active_bound hM1 hi))
        (by norm_num) ?_ (hband M hM).1 hM hU.le hΔ hδ hs hℓ0 (by rwa [abs_neg]) hL hrr
        hT₁ hT₂ hT₃
      unfold Continuation.apertureCost
      exact le_add_of_nonneg_right (by positivity))
  obtain ⟨hI,hle⟩ := A.rowInterval_le (site,0) (k₀ := k₀) hℓ0 hint
  refine ⟨hI,?_⟩
  obtain ⟨JF,hJF⟩ : ∃ x : ℝ, x = ‖((flowFactor site D
    hS hc h₁ : ℝ) : ℂ)‖ := ⟨_,rfl⟩
  rw [← hJF] at hb ⊢
  have hJ0 : 0 ≤ JF := hJF ▸ norm_nonneg _
  obtain ⟨Q,hQ⟩ : ∃ Q : ℝ, Q = (M * (1 + JF * M)) * (1 + Real.log N)^14 := ⟨_,rfl⟩
  have hQ0 : 0 ≤ Q := by
    rw [hQ]
    have : 0 ≤ Real.log N := Real.log_nonneg hN1
    positivity
  obtain ⟨DI,hD⟩ : ∃ DI : ℝ, DI = chordSup k₀ ℓ := ⟨_,rfl⟩
  have hℓ1' : ℓ ≤ 1 := hℓm.trans hℓ1
  have hσD : σ ≤ m*((3*Real.pi/2) * DI) := by
    rw [hD]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (chordSup_ge k₀ hℓ0 hℓ1') (by linarith))
    have h₀ : ((m*k₀ : ℝ) : AddCircle (2*Real.pi)) = m • (k₀ : AddCircle (2*Real.pi)) := by
      rw [← nsmul_eq_mul,AddCircle.coe_nsmul]
    rw [hσ,h₀,mul_add]
    exact add_le_add (norm_nsmul_le) le_rfl
  have hσ0 : 0 ≤ σ := by
    rw [hσ]; linarith [norm_nonneg ((m*k₀ : ℝ) : AddCircle (2*Real.pi))]
  have hσ2 : 3*σ^2 ≤ (9*Real.pi^2*m^2) * DI^2 := by
    have := pow_le_pow_left₀ hσ0 hσD 2
    have hD2 : 0 ≤ Real.pi^2*m^2*DI^2 := by positivity
    calc 3*σ^2 ≤ 3*(m*((3*Real.pi/2) * DI))^2 := by gcongr
      _ = (27/4)*(Real.pi^2*m^2*DI^2) := by ring
      _ ≤ 9*(Real.pi^2*m^2*DI^2) := by linarith
      _ = _ := by ring
  have hNL : 0 ≤ 1/N^L₀ := by positivity
  have e₁ : 3*M*(σ^2 * (1 + JF * M) * (1 + Real.log N)^14) = (3*σ^2)*Q := by rw [hQ]; ring
  have e₂ : DI^2 * (M * (1 + JF * M)) * (1 + Real.log N)^14 = DI^2*Q := by rw [hQ]; ring
  rw [e₁] at hb
  rw [← hD,e₂]
  have h2 : (3*σ^2) * Q + 1/N^L₀ ≤ (9*Real.pi^2*m^2) * (DI^2 * Q + 1/N^L₀) := by
    have hπ : (1:ℝ) ≤ 9*Real.pi^2*m^2 := by
      have h₃ : (1:ℝ) ≤ Real.pi^2 := one_le_pow₀ (by linarith [Real.pi_gt_three])
      have h₄ : (1:ℝ) ≤ (m:ℝ)^2 := one_le_pow₀ hm0
      nlinarith
    have h₅ := mul_le_mul_of_nonneg_right hσ2 hQ0
    have h₆ := mul_le_mul_of_nonneg_right hπ hNL
    calc (3*σ^2) * Q + 1/N^L₀ ≤ (9*Real.pi^2*m^2) * DI^2 * Q + (9*Real.pi^2*m^2) * (1/N^L₀) := by
          linarith
      _ = _ := by ring
  have hC0 : 0 ≤ max C₁ 0 := le_max_right _ _
  have hX0 : 0 ≤ (3*σ^2) * Q + 1/N^L₀ := by positivity
  rw [div_le_iff₀ hℓ0]
  refine hle.trans ((mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) hmℓ.le) hX0)) (by norm_num)).trans ?_)
  calc 2*(max C₁ 0*(m*ℓ)*((3*σ^2) * Q + 1/N^L₀))
      ≤ 2*(max C₁ 0*(m*ℓ)*((9*Real.pi^2*m^2) * (DI^2 * Q + 1/N^L₀))) := by gcongr
    _ = _ := by ring

open Joint Joint.RowFamily in
/-- For the static frequency the deviation is the phase of the row at zero rapidity minus its band
approximation, almost everywhere. -/
theorem deviation_static {ι : RowIndex d → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    [∀ i, Nonempty (ι i)] {R : ∀ i : RowIndex d, RectangleModule (ι i) d (i.1.val+1) (i.2+1)}
    (X : Rows hS D R hc g v)
    (hv : v ≠ 0) (A : Model g.equilibrium (X.family hv).operators ρ)
    (Dt : Transform ρ (cellCharge hS D hc g v))
    (P W : Fusion.Family d) (C : Cutoff) (M : ℝ) :
    ∀ᵐ w ∂cyclicLaw ρ (cellCharge hS D hc g v),
      RowSum.deviation (fun j => (RowFamily.extend A Dt j).F) site unitFlow
          P W 0 C M w =
        A.rowArg (site,0) w -
          RowSum.band (fun j => (RowFamily.extend A Dt j).F) P W 0 C M w := by
  filter_upwards [(extend A Dt site).real 0] with w hw
  rw [Complex.ofReal_zero] at hw
  unfold RowSum.deviation
  rw [frequency_static,Model.rowArg,← hw]

open Joint Joint.RowFamily in
/-- **The site momentum and its band approximation.** Let `k` be minus the phase of the row at
zero rapidity, the momentum conjugate to the translation by one site. Over an interval of length
`ℓ` between `N^(-a)` and `1/m`, about `k₀` and away from `π`, the mean of the modulus of the sum
of `k` and the band approximation at a cutoff scale `M ≤ N` is bounded by
`D_I² M (1 + |J| M) (1 + log N)^14 + N^(-L)`, up to a constant factor. -/
theorem static_interval_momentum
    (hF : Canonical hS D F) (hT : F.spectrum T)
    (X : FamilyRows hS D F hc g v) (hv : v ≠ 0)
    (h₁ : Periodic.width unitFlow + 1 ≤ m)
    (hR : DoubleRows.Separated (registers F) S v)
    (he : ‖cellCharge hS D hc g v‖ = 1)
    (C : Cutoff) (a L₀ : ℕ) :
    ∃ C₀ : ℝ, ∀ (A : Model g.equilibrium (X.family hv).operators ρ)
      (Dt : Transform ρ (cellCharge hS D hc g v))
      {N k₀ ℓ M : ℝ}, 2 ≤ N → 1 ≤ ℓ * N^a → m * ℓ ≤ 1 → |k₀| + ℓ ≤ Real.pi → 2 ≤ M →
      Fusion.width site ≤ M → M ≤ N →
      ∀ k : Ω → ℝ, (∀ w, k w = -A.rowArg (site,0) w) →
      IntegrableOn (fun w => k w + RowSum.band (fun j => (RowFamily.extend A Dt j).F)
          (Rows.tiltWeight F T hc)
          (flowWeight F T hc h₁) 0 C M w)
        {w | |k w - k₀| ≤ ℓ/2}
        (cyclicLaw ρ (cellCharge hS D hc g v)) ∧
      (∫ w in {w | |k w - k₀| ≤ ℓ/2}, |k w + RowSum.band (fun j => (RowFamily.extend A Dt j).F)
          (Rows.tiltWeight F T hc)
          (flowWeight F T hc h₁) 0 C M w|
          ∂(cyclicLaw ρ (cellCharge hS D hc g v))) / ℓ ≤
        C₀ * (chordSup k₀ ℓ ^ 2 * (M * (1 + ‖((flowFactor site D
          hS hc h₁ : ℝ) : ℂ)‖ * M)) * (1 + Real.log N)^14 + 1/N^L₀) := by
  obtain ⟨C₀,hC⟩ := static_interval (ρ := ρ) hF hT X hv h₁ hR he C a L₀
  refine ⟨C₀,fun A Dt N k₀ ℓ M hN hℓN hℓ1 hkπ hM hwidth hMN k hk => ?_⟩
  obtain ⟨hint,hb⟩ := hC A Dt hN hℓN hℓ1 hkπ hM hwidth hMN
  have hset : {w | |k w - k₀| ≤ ℓ/2} =
      A.rowInterval (site,0) k₀ ℓ := by
    ext w
    simp only [Set.mem_setOf_eq,Model.rowInterval,hk]
  rw [hset]
  have hae := ae_restrict_of_ae
    (s := A.rowInterval (site,0) k₀ ℓ) (deviation_static X hv A Dt
      (Rows.tiltWeight F T hc)
      (flowWeight F T hc h₁) C M)
  refine ⟨hint.neg.congr ?_,le_trans (le_of_eq ?_) hb⟩
  · filter_upwards [hae] with w hw
    rw [Pi.neg_apply,hw,hk]
    ring
  · congr 1
    refine integral_congr_ae ?_
    filter_upwards [hae] with w hw
    rw [hw,hk,← abs_neg]
    congr 1
    ring

end Momentum

end Kpz.ThermalPressure.Kernel
