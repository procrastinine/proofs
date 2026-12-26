import Kpz.ThermalPressure.FejerMean
import Kpz.ThermalPressure.SineFourier
import Kpz.ThermalPressure.SiteMoment
import Kpz.ThermalPressure.CellVariance
import Kpz.ThermalTransport.PacketVariance

/-!
# The current spectrum of a site and of a cell

The spin of a cell is the sum of the spins of its `m` sites. The variance of the integrated current
of a cell at the momentum `θ` is therefore the sum of the variances of a site over the `m` momenta
`(θ+2πj)/m`, with the susceptibilities as factors (`motion_fold`). The same is true for the doubling
defect of the asymmetry. The proof compares the Fourier coefficients, which are integrals over the
same spectral law. On the scale of the profile the cosine coefficients of the variance converge to
the profile of the trace state, and the sine coefficients of the doubling defect converge to zero
(`motion_coefficients`).
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalState.Fusion Kpz.ThermalDefect.Slots Kpz.Profile
open Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile.Scatter
open Kpz.Profile.Scatter.RectangleModule Kpz.Profile.Scatter.Cell MeasureTheory
open Kpz.ThermalPressure.Pulse Kpz.ThermalPressure.Origin
open scoped Topology InnerProductSpace

namespace Kpz.ThermalTransport

section Charge
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {E : Equilibrium H} (Q : Charge E) (t : ℝ)

lemma Charge.symm_periodic : Function.Periodic (fun k => Q.spectrum.symm.variance k t)
    (2*Real.pi) := by
  intro k
  have h₁ := ThermalPressure.Joint.variance_periodic Q t k 1
  have h₂ := ThermalPressure.Joint.variance_periodic Q t (-k) (-1)
  push_cast at h₁ h₂
  simp only [Spectrum.symm_variance]
  rw [show k+2*Real.pi = k+1*(2*Real.pi) by ring,h₁,
    show -(k+1*(2*Real.pi)) = -k + -1*(2*Real.pi) by ring,h₂]

end Charge

/-- The variance is determined by the two-point function up to a constant factor, at every momentum
where the momentum factor is not zero. -/
lemma Correlation.variance_congr {Y Y' : Correlation} {Z Z' : Spectrum} (hf : Y.HasTransform Z.S)
    (hf' : Y'.HasTransform Z'.S) {a : ℝ} (ha : a ≠ 0) (h : ∀ t x, Y'.C t x = a*Y.C t x) (k t : ℝ)
    (hk : Dk k ≠ 0) : Z'.variance k t = Z.variance k t := by
  have hχ : Y'.χ = a*Y.χ := by
    unfold Correlation.χ
    rw [← tsum_mul_left]
    exact tsum_congr (h 0)
  have hc (x : ℤ) : Y'.change t x = Y.change t x := by
    unfold Correlation.change
    rw [hχ,h,h,← mul_sub,mul_div_mul_left _ _ ha]
  rw [variance_quotient (X := Z') hk,variance_quotient (X := Z) hk,Y'.departure_eq_neg_sum hf',
    Y.departure_eq_neg_sum hf]
  simp only [hc]

end Kpz.ThermalTransport

namespace Kpz.ThermalPressure.Kernel
open Joint

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  {hS : IsDefiningSU S} {site : RowIndex d}
  {D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)} {m : ℕ} [NeZero m] {c κ : Flows}
  {hc : Periodic.width c + 1 ≤ m}
  {F : PhysicalFamily (square D hS (rank_bound site)) site}
  {g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1}
  {v : Fin n → ℝ} {T : Fusion.AtomTable}

/-- **The Fourier coefficients of the variance and of the doubling defect.** The first two statements
relate the coefficients for a cell to those for a site. The last statement contains the limits on the
scale of the profile, with an error that is a power of `N` times a polynomial in the distance and in
the time. -/
theorem motion_coefficients [NeZero (d-1)] (hd₂ : 2 ≤ d)
    {q : Matrix (Fin d) (Fin d) ℂ} {Γ : ℝ → ℝ} (hΓ : StrongLimit q Γ) (hq : qᴴ = q) (hq₀ : q ≠ 0)
    (hqt : trace q = 0)
    (hF : Canonical hS D F) (hE : IsExterior hS D F) (hT : F.spectrum T)
    (hκ : Periodic.width κ + 1 ≤ m) (ϑ : TimeWeight F T hc κ)
    (X : FamilyRows hS D F hc g v) (hv : v ≠ 0)
    (h₁ : Periodic.width unitFlow + 1 ≤ m)
    (hR : DoubleRows.Separated (registers F) S v)
    (he : ‖cellCharge hS D hc g v‖ = 1) (Y : Motion X κ) (B : Charge Y.E)
    (hB : B.q = cellCharge hS D hc g v) {U : Correlation} {Z : Spectrum}
    (hf : U.HasTransform Z.S) (hs : U.HasSine Z.S) (hZ : ∀ t, Continuous fun p => Z.doubling p t)
    (hU : ∀ t x, U.C t x = Y.correlation t x) :
    (∀ (t : ℝ) (x : ℤ),
      B.correlation.χ*∫ θ, Real.cos (x*θ)*B.spectrum.symm.variance θ t ∂circleMeasure =
        U.χ*∫ k, Real.cos ((x*m:ℤ)*k)*Z.variance k t ∂circleMeasure) ∧
    (∀ (t : ℝ) (x : ℤ),
      B.correlation.χ*∫ θ, Real.sin (x*θ)*B.spectrum.symm.doubling θ t ∂circleMeasure =
        U.χ*∫ k, Real.sin ((x*m:ℤ)*k)*Z.doubling k t ∂circleMeasure) ∧
    ∃ (a : ℕ) (δ K : ℝ), 0 < δ ∧ 0 < K ∧ ∀ᶠ N : ℝ in atTop, ∀ (τ : ℝ) (x : ℤ),
      |U.χ/(4*Real.pi)*(∫ k, Real.cos (x*k)*Z.variance k (τ*N^3) ∂circleMeasure)/N^2 -
        chi (S.V.act (Real.sqrt 2 • v))*scaledGamma Γ (ϑ.J*τ)
          (siteSpace hS D hc h₁*((x:ℝ)/N^2))/2| ≤ K*(1+|(x:ℝ)/N^2|+|τ|)^a*N^(-δ) ∧
      |U.χ/(4*Real.pi)*(∫ k, Real.sin (x*k)*Z.doubling k (τ*N^3) ∂circleMeasure)/N^2| ≤
        K*(1+|(x:ℝ)/N^2|+|τ|)^a*N^(-δ) := by
  obtain ⟨Ω,_,_,_,ρ,A,A₂,hspace,hrow⟩ := Y.realize hv
  let : MeasurableSpace Ω := borel Ω
  have : BorelSpace Ω := ⟨rfl⟩
  obtain ⟨Dt⟩ := transform_exists ρ he
  obtain ⟨ω,hωm,hω⟩ := A₂.frequency Dt (Y.core _)
  have hωκ := Y.isFrequency A₂ Dt hω
  obtain ⟨k,hk⟩ : ∃ k : Ω → ℝ, ∀ w, k w = -A.rowArg (site,0) w :=
    ⟨_,fun _ => rfl⟩
  have hk₂ (w) : k w = -A₂.rowArg (site,0) w := by
    rw [hk]; unfold Model.rowArg; rw [hrow]
  have hdelta : A₂.delta = A.delta := by funext w; unfold Model.delta; rw [hspace]
  obtain ⟨a,δ,K,hδ,hK,hlim⟩ := thermal_phase (ρ := ρ) hd₂ hΓ hq hq₀ hqt hF hE hT hκ ϑ X hv
    h₁ hR he
  have hi (t : ℝ) (x : ℤ) : Integrable (fun w => (1 - Real.cos (t*ω w + x*k w))/‖A₂.delta w‖^2)
      (cyclicLaw ρ (cellCharge hS D hc g v)) := by
    obtain ⟨N,hN,hN₀⟩ := (hlim.and (eventually_gt_atTop 0)).exists
    have h₂ := (hN (-(x:ℝ)/N^2) (t/N^3) A Dt k ω hωm hk hωκ).1
    refine h₂.congr (ae_of_all _ fun w => ?_)
    simp only
    rw [div_mul_cancel₀ _ (by positivity),div_mul_cancel₀ _ (by positivity),hdelta]
    congr 3; ring
  have hsite := site_sequence hv Y
  have hcoef (t : ℝ) (x : ℤ) := hsite.coefficients A₂ cellCharge_sum hk₂ hω hi hf hU t x
  have hBC (t : ℝ) (x : ℤ) : B.correlation.C t x =
      (⟪cellCharge hS D hc g v,Y.E.T x (Y.E.U t (cellCharge hS D hc g v))⟫_ℂ).re := by
    change (⟪B.q,Y.E.T x (Y.E.U t B.q)⟫_ℂ).re = _
    rw [hB]
  refine ⟨?_,?_,?_⟩
  · intro t x
    have h₂ := A₂.coefficients hωm hω (Y.core _) B.transform hBC (t := t) ((hi t 0).congr (ae_of_all _ fun w => by simp)) x
    have h₃ := hcoef t (x*m)
    have h₄ := hsite.cell_cos A₂ cellCharge_sum hk₂ x
    have h₅ := h₂.symm.trans ((integral_congr_ae (h₄.mono fun w hw => by rw [hw])).trans h₃)
    have hπ := Real.pi_pos
    rwa [div_mul_eq_mul_div,div_mul_eq_mul_div,div_left_inj₀ (by positivity)] at h₅
  · intro t x
    have h₂ := A₂.sine_coefficients hωm hω (Y.core _) B.sine_transform hBC (B.doubling_continuous t)
      ((hi (t/2) 0).congr (ae_of_all _ fun w => by simp)) x
    have h₃ := hsite.sine_coefficients A₂ cellCharge_sum hk₂ hω hi hωm hs hU (hZ t) (x*m)
    have h₄ := hsite.cell_sin A₂ cellCharge_sum hk₂ x
    have h₅ := h₂.symm.trans ((integral_congr_ae (h₄.mono fun w hw => by rw [hw])).trans h₃)
    have hπ := Real.pi_pos
    rwa [div_mul_eq_mul_div,div_mul_eq_mul_div,div_left_inj₀ (by positivity)] at h₅
  · obtain ⟨χ,hχ⟩ : ∃ χ, χ = chi (S.V.act (Real.sqrt 2 • v)) := ⟨_,rfl⟩
    obtain ⟨J₀,hJ₀⟩ : ∃ J, J = siteSpace hS D hc h₁ := ⟨_,rfl⟩
    rw [← hχ,← hJ₀] at hlim ⊢
    refine ⟨a,δ,3*K,hδ,by positivity,?_⟩
    filter_upwards [hlim,eventually_gt_atTop (0:ℝ)] with N hN hN₀ τ x
    obtain ⟨W,hW⟩ : ∃ W : ℝ → ℤ → ℝ, W = fun t x =>
      Sites.phase ρ (cellCharge hS D hc g v) A₂.delta k ω t x := ⟨_,rfl⟩
    have hphase (τ : ℝ) (x : ℤ) : |W (τ*N^3) x/N^2 - thermalShape Γ χ J₀ (ϑ.J*τ) ((x:ℝ)/N^2)| ≤
        K*(1+|(x:ℝ)/N^2|+|τ|)^a*N^(-δ) := by
      have h₂ := (hN (-((x:ℝ)/N^2)) τ A Dt k ω hωm hk hωκ).2
      have h₃ : (∫ w, (1 - Real.cos (τ*N^3*ω w - -((x:ℝ)/N^2)*N^2*k w))/‖A.delta w‖^2
          ∂cyclicLaw ρ (cellCharge hS D hc g v)) = W (τ*N^3) x := by
        rw [hW]
        unfold Sites.phase
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        simp only
        rw [neg_mul,div_mul_cancel₀ _ (by positivity),neg_mul,sub_neg_eq_add,hdelta]
      rw [h₃] at h₂
      change |W (τ*N^3) x/N^2 - thermalShape Γ χ J₀ (ϑ.J*τ) (-((x:ℝ)/N^2))| ≤ _ at h₂
      rwa [thermalShape_even,abs_neg] at h₂
    have hodd (τ : ℝ) (x : ℤ) : |(W (τ*N^3) x - W (τ*N^3) (-x))/N^2| ≤
        2*(K*(1+|(x:ℝ)/N^2|+|τ|)^a*N^(-δ)) := by
      have h₂ := hphase τ x
      have h₃ := hphase τ (-x)
      rw [show ((-x:ℤ):ℝ)/N^2 = -((x:ℝ)/N^2) by push_cast; ring,thermalShape_even,abs_neg] at h₃
      have b₂ := abs_le.mp h₂
      have b₃ := abs_le.mp h₃
      rw [sub_div,abs_le]
      constructor <;> linarith [b₂.1,b₂.2,b₃.1,b₃.2]
    have hsine : |U.χ/(4*Real.pi)*(∫ k, Real.sin (x*k)*Z.doubling k (τ*N^3) ∂circleMeasure)/N^2| ≤
        3*K*(1+|(x:ℝ)/N^2|+|τ|)^a*N^(-δ) := by
      obtain ⟨i₁,e₁⟩ := Sites.phase_sine hi (τ*N^3) x
      obtain ⟨i₂,e₂⟩ := Sites.phase_sine hi (τ*N^3/2) x
      have h₂ : U.χ/(4*Real.pi)*(∫ k, Real.sin (x*k)*Z.doubling k (τ*N^3) ∂circleMeasure) =
          (W (τ*N^3) x - W (τ*N^3) (-x))/2 - (W (τ/2*N^3) x - W (τ/2*N^3) (-x)) := by
        rw [← hsite.sine_coefficients A₂ cellCharge_sum hk₂ hω hi hωm hs hU (hZ _) x,hW,
          show τ/2*N^3 = τ*N^3/2 by ring]
        have h₃ : (Sites.phase ρ (cellCharge hS D hc g v) A₂.delta k ω (τ*N^3/2) x -
            Sites.phase ρ (cellCharge hS D hc g v) A₂.delta k ω (τ*N^3/2) (-x)) =
              2*∫ w, Real.sin (x*k w)*(Real.sin (τ*N^3/2*ω w)/‖A₂.delta w‖^2)
                ∂cyclicLaw ρ (cellCharge hS D hc g v) := by rw [e₂]; ring
        simp only
        rw [h₃,← e₁,← integral_const_mul]
        refine Eq.trans ?_ (integral_sub i₁ (i₂.const_mul 2))
        exact integral_congr_ae (ae_of_all _ fun w => by simp only; ring)
      rw [h₂]
      have b₁ := hodd τ x
      have b₂ := hodd (τ/2) x
      have b₃ : K*(1+|(x:ℝ)/N^2|+|τ/2|)^a*N^(-δ) ≤ K*(1+|(x:ℝ)/N^2|+|τ|)^a*N^(-δ) := by
        have h₇ : |τ/2| ≤ |τ| := by rw [abs_div,abs_two]; linarith [abs_nonneg τ]
        gcongr
      rw [show ((W (τ*N^3) x - W (τ*N^3) (-x))/2 - (W (τ/2*N^3) x - W (τ/2*N^3) (-x)))/N^2 =
        (W (τ*N^3) x - W (τ*N^3) (-x))/N^2/2 - (W (τ/2*N^3) x - W (τ/2*N^3) (-x))/N^2 by ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_div,abs_two]
      linarith
    refine ⟨?_,hsine⟩
    have h₂ := hphase τ x
    have h₃ := hphase τ (-x)
    have h₄ := hphase 0 x
    have h₅ : ((-x:ℤ):ℝ)/N^2 = -((x:ℝ)/N^2) := by push_cast; ring
    rw [h₅,thermalShape_even,abs_neg] at h₃
    rw [zero_mul,mul_zero,abs_zero,add_zero] at h₄
    have h₆ : K*(1+|(x:ℝ)/N^2|)^a*N^(-δ) ≤ K*(1+|(x:ℝ)/N^2|+|τ|)^a*N^(-δ) := by
      have h₇ : 1+|(x:ℝ)/N^2| ≤ 1+|(x:ℝ)/N^2|+|τ| := le_add_of_nonneg_right (abs_nonneg τ)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) h₇ a) hK.le) (Real.rpow_nonneg hN₀.le _)
    have h₇ : U.χ/(4*Real.pi)*(∫ k, Real.cos (x*k)*Z.variance k (τ*N^3) ∂circleMeasure) =
        (W (τ*N^3) x + W (τ*N^3) (-x))/2 - W 0 x := by
      rw [← hcoef,Sites.phase_cosine hi,hW]
    rw [h₇]
    unfold thermalShape at h₂ h₃ h₄
    rw [scaledGamma_zero] at h₄
    obtain ⟨z,hz⟩ : ∃ z, z = χ*scaledGamma Γ (ϑ.J*τ) (J₀*((x:ℝ)/N^2)) := ⟨_,rfl⟩
    obtain ⟨u,hu⟩ : ∃ u, u = χ*|J₀*((x:ℝ)/N^2)| := ⟨_,rfl⟩
    obtain ⟨e,hed⟩ : ∃ e, e = K*(1+|(x:ℝ)/N^2|+|τ|)^a*N^(-δ) := ⟨_,rfl⟩
    rw [← hed] at h₂ h₃ h₆
    have he₀ : 0 ≤ e := (abs_nonneg _).trans h₂
    rw [show 3*K*(1+|(x:ℝ)/N^2|+|τ|)^a*N^(-δ) = 3*e by rw [hed]; ring,← hz]
    rw [show χ*((|J₀*((x:ℝ)/N^2)| + scaledGamma Γ (ϑ.J*τ) (J₀*((x:ℝ)/N^2)))/2) = (u+z)/2 by
      rw [hu,hz]; ring] at h₂ h₃
    rw [show χ*((|J₀*((x:ℝ)/N^2)| + 0)/2) = u/2 by rw [hu]; ring] at h₄
    have b₂ := abs_le.mp h₂
    have b₃ := abs_le.mp h₃
    have b₄ := abs_le.mp (h₄.trans h₆)
    rw [show ((W (τ*N^3) x + W (τ*N^3) (-x))/2 - W 0 x)/N^2 - z/2 =
      ((W (τ*N^3) x/N^2 - (u+z)/2) + (W (τ*N^3) (-x)/N^2 - (u+z)/2))/2 - (W 0 x/N^2 - u/2) by ring]
    rw [abs_le]
    constructor <;> linarith [b₂.1,b₂.2,b₃.1,b₃.2,b₄.1,b₄.2]

section Fold
variable {E E' : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [CompleteSpace E'] {G : Equilibrium E}
  {G' : Equilibrium E'} (B : Charge G) (U : Charge G') {t : ℝ}

/-- **The variance of a cell is the sum of the variances of a site** over the momenta that belong to
the momentum of the cell. -/
theorem motion_fold (h : ∀ x : ℤ,
      B.correlation.χ*∫ θ, Real.cos (x*θ)*B.spectrum.symm.variance θ t ∂circleMeasure =
        U.correlation.χ*∫ k, Real.cos ((x*m:ℤ)*k)*U.spectrum.symm.variance k t ∂circleMeasure)
    (θ : ℝ) : m*(B.correlation.χ*B.spectrum.symm.variance θ t) =
      U.correlation.χ*Fejer.fold m (fun k => U.spectrum.symm.variance k t) θ :=
  Fejer.fold_unique (B.symm_continuous t) (B.symm_periodic t) (U.symm_continuous t)
    (U.symm_periodic t) h (fun x => by
      rw [Fejer.sine_zero (B.symm_even t),Fejer.sine_zero (U.symm_even t),mul_zero,mul_zero]) θ

/-- The doubling defect of a cell is the sum of the doubling defects of a site. -/
theorem doubling_fold (h : ∀ x : ℤ,
      B.correlation.χ*∫ θ, Real.sin (x*θ)*B.spectrum.symm.doubling θ t ∂circleMeasure =
        U.correlation.χ*∫ k, Real.sin ((x*m:ℤ)*k)*U.spectrum.symm.doubling k t ∂circleMeasure)
    (θ : ℝ) : m*(B.correlation.χ*B.spectrum.symm.doubling θ t) =
      U.correlation.χ*Fejer.fold m (fun k => U.spectrum.symm.doubling k t) θ :=
  Fejer.fold_unique (B.doubling_continuous t) (B.doubling_periodic t) (U.doubling_continuous t)
    (U.doubling_periodic t) (fun x => by
      rw [Fejer.cosine_zero (B.spectrum.symm_doubling_odd t),
        Fejer.cosine_zero (U.spectrum.symm_doubling_odd t),mul_zero,mul_zero]) h θ

end Fold

end Kpz.ThermalPressure.Kernel
