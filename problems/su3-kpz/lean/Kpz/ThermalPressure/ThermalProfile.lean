import Kpz.ThermalPressure.ProfileFactors
import Kpz.ThermalPressure.KernelExterior
import Kpz.ThermalDefect.RectangularChart

/-!
# The equilibrium profile

For a flow of the hierarchy on rectangular sites, at an inverse temperature where its time factor
is not zero, the two-point function of the spin has a limit on the scale `x ∼ t^{2/3}`. The limit
is the profile of the trace state on a dilated line, multiplied by the susceptibility. The error
is a power of the length, uniformly over bounded rescaled times. The proof includes the inverse
temperature zero.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalState.Fusion Kpz.ThermalDefect.Slots Kpz.Profile
open Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile.Scatter
open Kpz.Profile.Scatter.RectangleModule Kpz.Profile.Scatter.Cell MeasureTheory
open Kpz.ThermalPressure.Pulse Kpz.ThermalPressure.Origin SchwartzMap
open scoped Topology InnerProductSpace

namespace Kpz.ThermalPressure.Kernel

/-- The vector of a nonzero traceless charge is nonzero, because its susceptibility is
positive. -/
lemma density_ne {k : ℕ} [NeZero k] {η : Bond k} {β : ℝ} (g : GibbsLimit η β) {q : One k}
    (hq : trace q = 0) (hn : q ≠ 0) : g.form.embed (spinDensity q) ≠ 0 := by
  intro h
  refine (g.susceptibility_positive q hq hn).ne' ?_
  unfold GibbsLimit.susceptibility
  refine (tsum_congr fun x => ?_).trans tsum_zero
  have h₁ := InvariantForm.inner_embed g.form (spinDensity q) (translate x (spinDensity q))
  rw [h,inner_zero_left] at h₁
  exact (congrArg Complex.re h₁.symm).trans Complex.zero_re

lemma cellCharge_ne {n d p m : ℕ} [NeZero d] [NeZero p] [NeZero m] {S : Kpz.LaxFamily.Setting n d}
    (hS : IsDefiningSU S) {site : RowIndex d}
    (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)) {c : Flows}
    (hc : Periodic.width c + 1 ≤ m)
    (g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1) {v : Fin n → ℝ}
    (hv : v ≠ 0) : cellCharge hS D hc g v ≠ 0 :=
  density_ne g (cellSpin_trace ((spin hS D).ntr_act v))
    (cellSpin_ne_zero ((spin hS D).ntr_act v) ((spin hS D).act_ne_zero (spin_positive hS D) v hv))

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  (hS : IsDefiningSU S) {site : RowIndex d}
  (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)) {m : ℕ} [NeZero m] {c : Flows} (hc : Periodic.width c + 1 ≤ m) {β : ℝ}
  (g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) β)

lemma siteVector_smul (r : ℂ) (A : One d) (x : ℤ) :
    siteVector (m := m) (r • A) x = r • siteVector (m := m) A x := by
  apply Subtype.ext
  change emb _ 1 (loc 0 (inside _ (r • A))) = r • emb _ 1 (loc 0 (inside _ A))
  rw [← emb_smul]
  congr 1
  ext σ τ
  simp only [inside,loc,Matrix.smul_apply,Matrix.reindex_apply,Matrix.submatrix_apply,smul_eq_mul]
  split_ifs <;> ring

lemma siteSpin_smul (r : ℝ) (v : Fin n → ℝ) (x : ℤ) :
    siteSpin hS D hc g (r • v) x = (r:ℂ) • siteSpin hS D hc g v x := by
  unfold siteSpin
  rw [LaxFamily.Rep.act_smul,siteVector_smul,map_smul]

lemma siteCorrelation_smul (r : ℝ) (v : Fin n → ℝ) (t : ℝ) (x : ℤ) :
    siteCorrelation hS D hc g (r • v) t x = r^2*siteCorrelation hS D hc g v t x := by
  unfold siteCorrelation
  rw [siteSpin_smul,siteSpin_smul,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    ← mul_assoc,← Complex.ofReal_mul,Complex.re_ofReal_mul]
  ring

lemma cellCharge_smul
    (g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1)
    (r : ℝ) (v : Fin n → ℝ) :
    cellCharge hS D hc g (r • v) = (r:ℂ) • cellCharge hS D hc g v := by
  rw [cellCharge_sum,cellCharge_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => siteSpin_smul hS D hc g r v _

/-- Every direction of the spin is a multiple of one for which the charge of a cell is a unit
vector. -/
lemma unit_direction (hc : Periodic.width c + 1 ≤ m)
    (g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1) {v : Fin n → ℝ}
    (hv : v ≠ 0) : ∃ (r : ℝ) (w : Fin n → ℝ), 0 < r ∧ w ≠ 0 ∧ v = r • w ∧
      ‖cellCharge hS D hc g w‖ = 1 := by
  obtain ⟨r,hr⟩ : ∃ r, r = ‖cellCharge hS D hc g v‖ := ⟨_,rfl⟩
  have hr₀ : 0 < r := by rw [hr]; exact norm_pos_iff.mpr (cellCharge_ne hS D hc _ hv)
  refine ⟨r,r⁻¹ • v,hr₀,smul_ne_zero (inv_ne_zero hr₀.ne') hv,?_,?_⟩
  · rw [smul_smul,mul_inv_cancel₀ hr₀.ne',one_smul]
  · rw [cellCharge_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),← hr,
      inv_mul_cancel₀ hr₀.ne']

/-- The two-point function in the Gibbs state of `c` at the inverse temperature `β` is the one of
the dynamics of `c` in the state of `β c` at parameter one. -/
lemma gibbs_correlation {ι : RowIndex d → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    [∀ i, Nonempty (ι i)] {R : ∀ i : RowIndex d, RectangleModule (ι i) d (i.1.val+1) (i.2+1)}
    {hb : Periodic.width (β • c) + 1 ≤ m} {v : Fin n → ℝ}
    (X : Rows hS D R hb (gibbsState _ g hb) v)
    (hv : v ≠ 0) (t : ℝ) (x : ℤ) :
    (⟪siteSpin hS D hb (gibbsState _ g hb) v 0,
      (gibbsMotion X hv).E.U t (siteSpin hS D hb (gibbsState _ g hb) v x)⟫_ℂ).re =
        siteCorrelation hS D hc g v t x :=
  congrArg Complex.re (g.absorbed_inner (energy_multiple _ hc hb) _ _ t)

omit [NeZero d] in
lemma spinVariance_smul (r : ℝ) (v : Fin n → ℝ) :
    spinVariance d (r • v) = r^2*spinVariance d v := by
  unfold spinVariance
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow]
  rw [← Finset.mul_sum,mul_div_assoc]

/-- The rows with exterior registers and their spectral data exist. -/
lemma exterior_data {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
    (hS : IsDefiningSU S) {site : RowIndex d}
    (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)) :
    ∃ (F : PhysicalFamily (square D hS (rank_bound site)) site) (T : Fusion.AtomTable),
      Canonical hS D F ∧ IsExterior hS D F ∧ F.spectrum T ∧
      ∀ v : Fin n → ℝ, DoubleRows.Separated (registers F) S v := by
  obtain ⟨F,hF,hR,hE⟩ := exterior_family (site := site) hS D
  obtain ⟨T,hT⟩ := PhysicalFamily.charts_spectrum (charts hS D F hF) (probe_swap hS D F)
  exact ⟨F,T,hF,hE,hT,hR⟩

lemma siteSpace_factor (h₁ : Periodic.width unitFlow + 1 ≤ m) :
    siteSpace hS D hc h₁ = spaceRate hS D c :=
  flowFactor_speed hS D hc h₁

/-- The limit for a charge whose sum over a cell is a unit vector. -/
theorem unit_rate [NeZero (d-1)] (hd₂ : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ}
    {Γ : ℝ → ℝ} (hΓ : StrongLimit q Γ) (hq : qᴴ = q) (hq₀ : q ≠ 0) (hqt : trace q = 0)
    (h₁ : Periodic.width unitFlow + 1 ≤ m) (hb : Periodic.width (β • c) + 1 ≤ m)
    {v : Fin n → ℝ} (hv : v ≠ 0) (he : ‖cellCharge hS D hb (gibbsState _ g hb) v‖ = 1)
    (R : ℝ) (φ : 𝓢(ℝ,ℂ)) :
    ∃ B δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℝ in atTop, ∀ τ : ℝ, |τ| ≤ R →
      ‖(∑' x : ℤ, φ ((x:ℝ)/N^2)*(siteCorrelation hS D hc g v (τ*N^3) x:ℂ)) -
        ∫ x, first (first φ) x*(thermalShape Γ (chi (S.V.act (Real.sqrt 2 • v)))
          (spaceRate hS D (β • c)) (flowTime hS D c β*τ) x:ℂ)‖ ≤ B*N^(-δ) := by
  obtain ⟨F,T,hF,hE,hT,hR⟩ :=
    exterior_data hS D
  obtain ⟨X⟩ := rows_exist hS D
    (registers F) hb (gibbsState _ g hb) hv
  have h := thermal_rate hd₂ hΓ hq hq₀ hqt hF hE hT hc
    (gibbsWeight hF hT hc β hb) X hv h₁
    (hR v) he (gibbsMotion X hv) R φ
  have hJ : (gibbsWeight hF hT hc β hb).J =
      flowTime hS D c β := flowTime_factor hS D hc β
  rw [hJ,siteSpace_factor] at h
  simp only [Motion.correlation,gibbs_correlation hS D hc g X hv] at h
  exact h

/-- The profile for the flow `c` at the inverse temperature `β` and the time `τN³`. The error is a
power of `N`, uniformly over bounded `τ`. -/
theorem flow_rate [NeZero (d-1)] (hd₂ : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ}
    {Γ : ℝ → ℝ} (hΓ : StrongLimit q Γ) (hq : qᴴ = q) (hq₀ : q ≠ 0) (hqt : trace q = 0)
    (h₁ : Periodic.width unitFlow + 1 ≤ m) (hb : Periodic.width (β • c) + 1 ≤ m)
    {v : Fin n → ℝ} (hv : v ≠ 0) (R : ℝ) (φ : 𝓢(ℝ,ℂ)) :
    ∃ B δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℝ in atTop, ∀ τ : ℝ, |τ| ≤ R →
      ∀ hs : |flowTime hS D c β*τ|^(2/3:ℝ)/spaceRate hS D (β • c) ≠ 0,
      ‖(∑' x : ℤ, φ ((x:ℝ)/N^2)*(siteCorrelation hS D hc g v (τ*N^3) x:ℂ)) -
        ((chain hS D).susceptibility v (β • c):ℂ)*
        testLimit Γ (dilate (|flowTime hS D c β*τ|^(2/3:ℝ)/spaceRate hS D (β • c)) hs φ)‖ ≤
          B*N^(-δ) := by
  obtain ⟨r,w,hr₀,hw₀,hvw,hw₁⟩ := unit_direction hS D hb (gibbsState _ g hb) hv
  obtain ⟨B,δ,hδ,h⟩ := unit_rate hS D hc g hd₂ hΓ hq hq₀ hqt h₁ hb hw₀ hw₁ R φ
  refine ⟨r^2*B,δ,hδ,h.mono fun N hN τ hτ hs => ?_⟩
  have hτ₀ : flowTime hS D c β*τ ≠ 0 := by
    intro h₀
    rw [h₀,abs_zero,Real.zero_rpow (by norm_num),zero_div] at hs
    exact hs rfl
  have h := hN τ hτ
  rw [charge_variance hS,
    thermal_pairing hΓ hd₂ hq hq₀ hqt _ (spaceRate_pos hS D (β • c)) hτ₀ φ hs] at h
  have h₂ := mul_le_mul_of_nonneg_left h (sq_nonneg r)
  have h₃ : (r^2:ℝ) = ‖((r^2:ℝ):ℂ)‖ := by
    rw [Complex.norm_real,Real.norm_of_nonneg (sq_nonneg r)]
  conv_lhs at h₂ => rw [h₃,← norm_mul,mul_sub,← tsum_mul_left]
  rw [susceptibility_factor hS D hv,hvw,spinVariance_smul,mul_assoc (r^2),Complex.ofReal_mul (r^2),
    mul_assoc,mul_assoc]
  refine (le_of_eq (congrArg norm (congrArg₂ (· - ·) (tsum_congr fun x => ?_) rfl))).trans h₂
  rw [siteCorrelation_smul,Complex.ofReal_mul]
  ring

end Kpz.ThermalPressure.Kernel
