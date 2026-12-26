import Kpz.ThermalPressure.JointRowHat
import Kpz.ThermalPressure.KernelApprox

/-!
# The sine comparison for the static frequency

The static frequency of a row is its phase at zero rapidity. It has no difference quotient to
approximate its exponential by integer powers of the row, as the frequencies with at least one
derivative have. Localized by a hat in the phase itself, however, the exponential at any real
time is approximated by a polynomial in the row at zero rapidity whose degree is a multiple of
the time. The test vectors of the sine of the static frequency minus its band are therefore
again close to words of rows applied to the charge.
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut
open scoped Topology BigOperators ENNReal ComplexConjugate

namespace Kpz.ThermalPressure.SineSymbol

open Set Riemann Kpz.ThermalState.Fusion Kpz.Profile.Scatter.Cell

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {d : ℕ} [NeZero d]
  {F : RowIndex d → Ω → ℂ → ℂ} {b : RowIndex d × ℝ → ℝ} {M U T B Δ t : ℝ} {K : ℕ}

omit [IsFiniteMeasure μ] [NeZero d] in
lemma bound_static (r : ℕ) : bound μ 0 r b M B Δ K 0 t =
    |t| * ∑ i ∈ rowSupport d M, (μ.real univ * (∫ u in (Ioc (-(K*Δ)) (K*Δ))ᶜ, |b (i,u)|) +
      PhaseEnergy.slope μ B * Δ * ∫ u, |b (i,u)|) +
    μ.real univ * ∑ i ∈ rowSupport d M, ∑ k ∈ Finset.range (2*K), 2 * (t * cell b Δ K i k)^2 := by
  simp [bound]

omit [NeZero d] in
/-- The mean error of the product of the factors that approximates the exponential of `-i t`
times the band. -/
theorem band_exp_moment {q : ℕ} (hreg : ∀ i, RegularRow μ (F i))
    (hE : ∀ i ∈ rowSupport d M, PhaseEnergy μ (F i) T B)
    (hT : 0 ≤ T) (hb : BandBound M U q b) (hm : 2 ≤ M) (hU : 0 ≤ U) (hB : 1 ≤ B) (hΔ : 0 ≤ Δ)
    (hs : ∀ i ∈ rowSupport d M, ∀ k ∈ Finset.range (2*K), |t * cell b Δ K i k| ≤ 1) :
    ∫⁻ w, ‖Complex.exp (-(Complex.I *
        ((t * Cut.weighted (rowMeasure d) b (RowSum.angle F) w : ℝ) : ℂ))) -
        bandProd F b M Δ K t w‖ₑ ∂μ ≤
      ENNReal.ofReal (bound μ 0 1 b M B Δ K 0 t) := by
  have hp : ∀ i ∈ rowSupport d M, ∀ w, PhasePath (F i w) := fun i hi => (hE i hi).phase
  set c₀ := ∑ i ∈ rowSupport d M, ∑ k ∈ Finset.range (2*K), 2 * (t * cell b Δ K i k)^2
  have hc₀ : 0 ≤ c₀ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => by positivity
  have hang := RowSum.angle_measurable hreg
  have hy : Measurable fun w => Cut.weighted (rowMeasure d) b (RowSum.angle F) w -
      BandSum.sum F b M Δ K w := by
    refine (Cut.measurable_weighted (rowMeasure d) hb.measurable hang).sub ?_
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ => ?_
    exact (hang.comp (f := fun w => (w,(i,node Δ K k))) (measurable_id.prodMk
      measurable_const)).const_mul _
  have hpt (w : Ω) : ‖Complex.exp (-(Complex.I *
        ((t * Cut.weighted (rowMeasure d) b (RowSum.angle F) w : ℝ) : ℂ))) -
        bandProd F b M Δ K t w‖ₑ ≤
      ENNReal.ofReal |t| * ‖Cut.weighted (rowMeasure d) b (RowSum.angle F) w -
          BandSum.sum F b M Δ K w‖ₑ + ENNReal.ofReal c₀ := by
    have h₁ : ‖Complex.exp (-(Complex.I * ((t * Cut.weighted (rowMeasure d) b (RowSum.angle F) w :
        ℝ) : ℂ))) - Complex.exp (-(Complex.I * ((t * BandSum.sum F b M Δ K w : ℝ) : ℂ)))‖ ≤
        |t| * |Cut.weighted (rowMeasure d) b (RowSum.angle F) w - BandSum.sum F b M Δ K w| := by
      have := norm_exp_sub_exp (-(t * Cut.weighted (rowMeasure d) b (RowSum.angle F) w))
        (-(t * BandSum.sum F b M Δ K w))
      have h₁ (x : ℝ) : Complex.I * ((-x : ℝ) : ℂ) = -(Complex.I * (x : ℂ)) := by push_cast; ring
      rw [h₁,h₁] at this
      refine this.trans (le_of_eq ?_)
      rw [← abs_mul,← abs_neg]; congr 1; ring
    have h₂ := norm_sub_le_norm_sub_add_norm_sub (Complex.exp (-(Complex.I *
        ((t * Cut.weighted (rowMeasure d) b (RowSum.angle F) w : ℝ) : ℂ))))
      (Complex.exp (-(Complex.I * ((t * BandSum.sum F b M Δ K w : ℝ) : ℂ)))) (bandProd F b M Δ K t w)
    rw [← ofReal_norm_eq_enorm]
    refine (ENNReal.ofReal_le_ofReal (h₂.trans (add_le_add h₁ (bandProd_error hp hs w)))).trans
      (le_of_eq ?_)
    rw [ENNReal.ofReal_add (by positivity) hc₀,ENNReal.ofReal_mul (abs_nonneg _),
      Real.eNorm_eq_ofReal_abs]
  have hBd := BandSum.band_moment hb hm hU hreg hE hT hΔ K
  have h₂ : 0 ≤ ∑ i ∈ rowSupport d M, (μ.real univ *
      (∫ u in (Ioc (-(K*Δ)) (K*Δ))ᶜ, |b (i,u)|) +
      PhaseEnergy.slope μ B * Δ * ∫ u, |b (i,u)|) := by
    refine Finset.sum_nonneg fun i _ => ?_
    have h₃ : 0 ≤ ∫ u in (Ioc (-(K*Δ)) (K*Δ))ᶜ, |b (i,u)| :=
      setIntegral_nonneg measurableSet_Ioc.compl fun u _ => abs_nonneg _
    have h₄ : 0 ≤ ∫ u, |b (i,u)| := integral_nonneg fun u => abs_nonneg _
    have hsl : 0 ≤ PhaseEnergy.slope μ B := by
      have := Real.log_nonneg hB
      unfold PhaseEnergy.slope
      positivity
    positivity
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_right _ measurable_const,lintegral_const_mul _ hy.eNorm,lintegral_const,
    bound_static,ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) h₂) (by positivity),
    ENNReal.ofReal_mul (abs_nonneg _),ENNReal.ofReal_mul measureReal_nonneg,
    ofReal_measureReal (measure_ne_top μ univ),mul_comm (μ univ)]
  gcongr

end Kpz.ThermalPressure.SineSymbol

/-- The flow whose frequency without derivatives is the phase of the row at zero rapidity. -/
abbrev Kpz.ThermalPressure.unitFlow : Kpz.ThermalHierarchy.Flows := Finsupp.single 0 1

lemma Kpz.ThermalPressure.frequency_static {Ω : Type*} (F : Ω → ℂ → ℂ) (w : Ω) :
    frequency F unitFlow 0 w = Complex.arg (F w 0) := by
  have h₁ : ((stripPhase (F w) ((0:ℝ):ℂ)).re) = Complex.arg (F w 0) := by
    rw [Complex.ofReal_zero,stripPhase,stripLog_zero]
    simp [Complex.log_im]
  simp only [frequency,observation,unitFlow]
  rw [Finsupp.support_single _ one_ne_zero,Finset.sum_singleton]
  simpa using h₁

namespace Kpz.ThermalPressure.Joint

open ThermalTransport SineSymbol Riemann Kpz.ThermalState.Fusion Kpz.Profile.Scatter.Cell

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  {d : ℕ} [NeZero d] {R : RowIndex d × ℝ → H →L[ℂ] H} {E : Equilibrium H}
  {ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)} {e : H}

/-- The polynomial in rows that approximates the sine of `t` times the static frequency minus
its band, localized by a hat in the phase at zero rapidity. -/
def Model.staticSymbol (A : Model E R ρ) (site : RowIndex d) (b : RowIndex d × ℝ → ℝ)
    (M Δ k₀ h : ℝ) (K L : ℕ) (t : ℝ) (x : X) : ℂ :=
  (A.rowWave (site,0) k₀ h t L x * bandProd A.phases b M Δ K t x -
    conj (A.rowWave (site,0) k₀ h t L x * bandProd A.phases b M Δ K t x)) / (2 * Complex.I)

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] [NeZero d] in
lemma Model.staticSymbol_poly (A : Model E R ρ) (site : RowIndex d) (b : RowIndex d × ℝ → ℝ)
    (M Δ k₀ : ℝ) {h : ℝ} (hh : 0 < h) (K L : ℕ) (t : ℝ) :
    A.IsPoly (L + (rowSupport d M).card * (2*K)) ((2*L+1)*h * productWeight b M Δ K t)
      (A.staticSymbol site b M Δ k₀ h K L t) := by
  have hEP := (A.rowWave_poly (site,(0:ℝ)) (k₀ := k₀) (τ := t) hh L).mul
    (Model.bandProd_poly (A := A) b M Δ K t) (by positivity)
  have h₁ := (hEP.smul (1/(2*Complex.I))).add (hEP.conj.smul (-(1/(2*Complex.I))))
  refine (h₁.mono le_rfl (le_of_eq ?_)).congr fun x => ?_
  · simp only [norm_neg,norm_div,norm_one,norm_mul,Complex.norm_I,Complex.norm_two]
    ring
  · rw [Model.staticSymbol]
    ring

omit [CompactSpace X] [T2Space X] [NeZero d] in
lemma Model.bandProd_measurable (A : Model E R ρ) (b : RowIndex d × ℝ → ℝ) (M Δ : ℝ) (K : ℕ)
    (t : ℝ) : Measurable (bandProd A.phases b M Δ K t) := by
  have : bandProd A.phases b M Δ K t = fun w => ∏ i ∈ rowSupport d M, ∏ k ∈ Finset.range (2*K),
      factor (t * cell b Δ K i k) (A.row (i,node Δ K k) w) := by
    funext w
    simp [bandProd,Model.phases]
  rw [this]
  refine Finset.measurable_prod _ fun i _ => Finset.measurable_prod _ fun k _ => ?_
  unfold factor
  have := (A.row (i,node Δ K k)).continuous.measurable
  fun_prop

omit [NeZero d] in
/-- At one time, the test vector of the static frequency, localized by a hat in the phase at zero
rapidity, is within an explicit distance of the image of the charge under the polynomial. -/
theorem static_vector (A : Model E R ρ) (D : Transform ρ e) (he : ‖e‖ = 1)
    {F : RowIndex d → X → ℂ → ℂ} (hF : ∀ i (u : ℝ), ∀ᵐ x ∂cyclicLaw ρ e, F i x u = A.row (i,u) x)
    {site : RowIndex d} {M U Tw B Δ t k₀ h : ℝ} {q K L : ℕ} {b : RowIndex d × ℝ → ℝ}
    (hreg : ∀ i, RegularRow (cyclicLaw ρ e) (F i))
    (hE : ∀ i ∈ rowSupport d M, PhaseEnergy (cyclicLaw ρ e) (F i) Tw B)
    (hT : 0 ≤ Tw) (hB : 1 ≤ B) (hb : BandBound M U q b) (hm : 2 ≤ M) (hU : 0 ≤ U)
    (hΔ : 0 ≤ Δ) (hs : ∀ i ∈ rowSupport d M, ∀ k ∈ Finset.range (2*K), |t * cell b Δ K i k| ≤ 1)
    (hh : 0 < h) (hk : |k₀| + h ≤ Real.pi) (hL : 2*|t| ≤ L) (Z : Jet.Test X)
    (hZ : ∀ w, Z.z w = Real.sin (t * (frequency (F site) unitFlow 0 w -
        Cut.weighted (rowMeasure d) b (RowSum.angle F) w))) {φ : C(X,ℂ)}
    (hφ : ∀ w, φ w = A.staticSymbol site b M Δ k₀ h K L t w) :
    ∃ b₁ : H, coeff D b₁ =ᵐ[cyclicLaw ρ e]
        (fun w => ((A.rowBump (site,0) k₀ h w : ℝ) : ℂ) * (Z.z w : ℂ)) ∧ ‖b₁‖ ≤ 1 ∧
      ‖b₁ - ρ φ e‖ ≤ Real.sqrt (4 * bound (cyclicLaw ρ e) 0 1 b M B Δ K 0 t +
        2 * (8 / (Real.pi * h) * ((4:ℝ)/((L:ℝ)+1)))^2) := by
  let : IsProbabilityMeasure (cyclicLaw ρ e) := cyclicLaw_probability ρ _ he
  set P : X → ℂ := bandProd A.phases b M Δ K t with hP
  set u : X → ℂ := fun w => ((A.rowBump (site,0) k₀ h w : ℝ) : ℂ) * (Z.z w : ℂ)
  have hψ₁ (w : X) : ‖((A.rowBump (site,0) k₀ h w : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (NNReal.coe_nonneg _)]
    exact_mod_cast A.rowBump_le_one (site,(0:ℝ)) hh w
  have hu : Measurable u :=
    (Complex.measurable_ofReal.comp (measurable_subtype_coe.comp
      (A.rowBump_measurable (site,(0:ℝ)) k₀ h))).mul (Complex.measurable_ofReal.comp Z.measurable)
  have hu₁ (w : X) : ‖u w‖ ≤ 1 := by
    simp only [u,norm_mul]
    exact mul_le_one₀ (hψ₁ w) (norm_nonneg _) (by
      rw [Complex.norm_real,Real.norm_eq_abs]; exact Z.bound w)
  obtain ⟨b₁,hb₁,hn₁,hd⟩ := test_vector D he hu hu₁ φ
  refine ⟨b₁,hb₁,hn₁,?_⟩
  set ε := 8 / (Real.pi * h) * ((4:ℝ)/((L:ℝ)+1))
  have hε : 0 ≤ ε := by positivity
  set β : X → ℂ := fun w => Complex.exp (-(Complex.I *
    ((t * Cut.weighted (rowMeasure d) b (RowSum.angle F) w : ℝ) : ℂ)))
  have hβ₁ (w : X) : ‖β w‖ = 1 := by simp only [β]; rw [Complex.norm_exp]; simp
  have hP₁ (w : X) : ‖P w‖ ≤ 1 := bandProd_norm (fun i _ w u => A.phases_unit _ _ _) w
  have hPm : Measurable P := A.bandProd_measurable b M Δ K t
  have hβm : Measurable β := by
    have := Cut.measurable_weighted (rowMeasure d) hb.measurable (RowSum.angle_measurable hreg)
    simp only [β]
    fun_prop
  have hpt : ∀ᵐ w ∂cyclicLaw ρ e,
      ‖u w - φ w‖^2 ≤ 4 * ‖β w - P w‖ + 2 * ε^2 := by
    filter_upwards [hF site 0] with w hω'
    have hω : frequency (F site) unitFlow 0 w = A.rowArg (site,0) w := by
      rw [frequency_static,Model.rowArg,← hω',Complex.ofReal_zero]
    set E₀ := A.rowWave (site,0) k₀ h t L w
    set a : ℂ := ((A.rowBump (site,0) k₀ h w : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((t * A.rowArg (site,0) w : ℝ) : ℂ))
    have ha₁ : ‖a‖ ≤ 1 := by
      simp only [a,norm_mul]
      rw [mul_comm Complex.I,Complex.norm_exp_ofReal_mul_I,mul_one]
      exact hψ₁ w
    have h₂ : ‖a - E₀‖ ≤ ε := A.rowBump_truncate (site,(0:ℝ)) hh hk hL w
    have hue : u w = (a * β w - conj (a * β w)) / (2 * Complex.I) := by
      have h₃ : a * β w = ((A.rowBump (site,0) k₀ h w : ℝ) : ℂ) * Complex.exp (Complex.I *
          ((t * (A.rowArg (site,0) w - Cut.weighted (rowMeasure d) b (RowSum.angle F) w) : ℝ) :
            ℂ)) := by
        simp only [a,β]
        rw [mul_assoc,← Complex.exp_add]
        congr 2
        push_cast
        ring
      simp only [u]
      rw [hZ w,hω,sin_eq,h₃,map_mul,Complex.conj_ofReal]
      ring
    have h₄ : ‖u w - φ w‖ ≤ ‖β w - P w‖ + ε := by
      rw [hφ,hue,Model.staticSymbol]
      refine (im_part_le _ _).trans ?_
      have h₅ : a * β w - E₀ * P w = a * (β w - P w) + (a - E₀) * P w := by ring
      rw [h₅]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) ha₁
      · rw [norm_mul]
        exact (mul_le_mul h₂ (hP₁ w) (norm_nonneg _) hε).trans_eq (mul_one _)
    have h₅ := norm_nonneg (u w - φ w)
    have h₆ := norm_nonneg (β w - P w)
    have h₇ : ‖β w - P w‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hβ₁ w,hP₁ w])
    nlinarith [mul_le_mul h₄ h₄ h₅ (add_nonneg h₆ hε),mul_nonneg h₆ (sub_nonneg.mpr h₇),
      sq_nonneg (‖β w - P w‖ - ε)]
  have hfm : Measurable fun w => ‖β w - P w‖ := (hβm.sub hPm).norm
  have hfi : Integrable (fun w => ‖β w - P w‖) (cyclicLaw ρ e) := by
    refine Integrable.of_bound hfm.aestronglyMeasurable 2 (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans (by linarith [hβ₁ w,hP₁ w])
  have hgi : Integrable (fun w => 4 * ‖β w - P w‖ + 2 * ε^2)
      (cyclicLaw ρ e) := (hfi.const_mul 4).add (integrable_const _)
  have hint : ∫ w, ‖u w - φ w‖^2 ∂cyclicLaw ρ e ≤
      4 * (∫ w, ‖β w - P w‖ ∂cyclicLaw ρ e) + 2 * ε^2 := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun w => by positivity) hgi hpt).trans
      (le_of_eq ?_)
    rw [integral_add (hfi.const_mul 4) (integrable_const _),integral_const_mul,integral_const]
    simp
  have hbd := bound_nonneg (μ := cyclicLaw ρ e) (c := 0) (r := 1) (b := b)
    (M := M) (K := K) (t := t) hB le_rfl hΔ
  have hmom := band_exp_moment (μ := cyclicLaw ρ e) (F := F) hreg hE hT hb
    hm hU hB hΔ hs
  have hae : ∀ᵐ w ∂cyclicLaw ρ e, bandProd F b M Δ K t w = P w := by
    have h₂ : ∀ᵐ x ∂cyclicLaw ρ e, ∀ i ∈ rowSupport d M,
        ∀ k ∈ Finset.range (2*K), F i x (node Δ K k) = A.phases i x (node Δ K k) :=
      (Filter.eventually_all_finset _).mpr fun i _ => (Filter.eventually_all_finset _).mpr
        fun k _ => (hF i (node Δ K k)).mono fun x hx => by
          rw [Model.phases,Complex.ofReal_re]; exact hx
    filter_upwards [h₂] with x hx
    simp only [P,bandProd]
    exact Finset.prod_congr rfl fun i hi => Finset.prod_congr rfl fun k hk => by rw [hx i hi k hk]
  have hZf : ∫ w, ‖β w - P w‖ ∂cyclicLaw ρ e ≤
      bound (cyclicLaw ρ e) 0 1 b M B Δ K 0 t := by
    rw [integral_norm_eq_lintegral_eNorm (f := fun w => β w - P w)
      (hβm.sub hPm).aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal hbd (le_trans (le_of_eq ?_) hmom)
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with w hw
    rw [hw]
  rw [← Real.sqrt_sq (norm_nonneg (b₁ - ρ φ e)),hd]
  exact Real.sqrt_le_sqrt (by linarith)


end Kpz.ThermalPressure.Joint

section Static

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy MeasureTheory
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology ContDiff
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ThermalPressure.Kernel

open Kpz.Profile Kpz.Profile.Scatter.Cell Kpz.Profile.Scatter
open Kpz.ThermalDefect.Slots Kpz.ThermalDefect.Slots.Rectangular
open Kpz.Profile.Scatter.RectangleModule Joint

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  {hS : IsDefiningSU S} {site : RowIndex d}
  {D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)}
  {F : PhysicalFamily (square D hS (rank_bound site)) site} {T : Fusion.AtomTable}
  {m : ℕ} [NeZero m] {c : Flows} {hc : Periodic.width c + 1 ≤ m}
  {g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1} {v : Fin n → ℝ}
  {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {ρ : C(Ω,ℂ) →⋆ₐ[ℂ] (g.form.H →L[ℂ] g.form.H)}

namespace Rows

variable (X : FamilyRows hS D F hc g v) (hv : v ≠ 0)
  (A : Model g.equilibrium (X.family hv).operators ρ)

open SineSymbol Riemann in
/-- At one time, the test vector of the static frequency, localized by a hat in the phase at zero
rapidity, is within an explicit distance of a combination of words of rows applied to the
charge. -/
theorem static_approx (he : ‖cellCharge hS D hc g v‖ = 1)
    (Dt : Transform ρ (cellCharge hS D hc g v))
    {M U Tw B Δ t k₀ hψ : ℝ} {q K L rr : ℕ} {b : RowIndex d × ℝ → ℝ}
    (hreg : ∀ i, RegularRow (cyclicLaw ρ (cellCharge hS D hc g v)) (RowFamily.extend A Dt i).F)
    (hE : ∀ i ∈ rowSupport d M,
      PhaseEnergy (cyclicLaw ρ (cellCharge hS D hc g v)) (RowFamily.extend A Dt i).F Tw B)
    (hT : 0 ≤ Tw) (hB : 1 ≤ B) (hb : BandBound M U q b) (hm : 2 ≤ M) (hU : 0 ≤ U)
    (hΔ : 0 ≤ Δ) (hs : ∀ i ∈ rowSupport d M, ∀ k ∈ Finset.range (2*K), |t * cell b Δ K i k| ≤ 1)
    (hψ₀ : 0 < hψ) (hk : |k₀| + hψ ≤ Real.pi) (hL : 2*|t| ≤ L)
    (hrr : ThermalTransport.Supported (spinDensity (cellSpin ((spin hS D).act v) m)) rr)
    (Z : Jet.Test Ω) (hZ : ∀ w, Z.z w = Real.sin (t *
      (frequency (RowFamily.extend A Dt site).F unitFlow 0 w -
        Cut.weighted (rowMeasure d) b (RowSum.angle fun j => (RowFamily.extend A Dt j).F) w))) :
    ∃ b₁ b₂ : g.form.H, coeff Dt b₁ =ᵐ[cyclicLaw ρ (cellCharge hS D hc g v)]
        (fun w => ((A.rowBump (site,0) k₀ hψ w : ℝ) : ℂ) * (Z.z w : ℂ)) ∧ ‖b₁‖ ≤ 1 ∧
      X.WordSum (L + (rowSupport d M).card * (2*K))
        ((2*L+1)*hψ * productWeight b M Δ K t *
          max 1 ‖spinDensity (cellSpin ((spin hS D).act v) m)‖) rr b₂ ∧
      ‖b₁ - b₂‖ ≤ Real.sqrt (4 * bound (cyclicLaw ρ (cellCharge hS D hc g v)) 0 1 b M B Δ K 0 t +
        2 * (8 / (Real.pi * hψ) * ((4:ℝ)/((L:ℝ)+1)))^2) := by
  obtain ⟨f,hf,hw⟩ := word_vector X hv A
    (A.staticSymbol_poly site b M Δ k₀ hψ₀ K L t) hrr (fun _ => 1) 0
  have hsum : ∑ j ∈ Finset.Icc (-((0:ℕ):ℤ)) (0:ℕ), ‖(fun _ : ℤ => (1:ℂ)) j‖ = 1 := by simp
  rw [hsum,mul_one,add_zero] at hw
  have hφ (w : Ω) : (f * ∑ j ∈ Finset.Icc (-((0:ℕ):ℤ)) (0:ℕ), (fun _ => (1:ℂ)) j • A.space j) w =
      A.staticSymbol site b M Δ k₀ hψ K L t w := by
    have h₀ : A.space 0 w = 1 := by rw [A.space_zero]; rfl
    simp [hf,h₀]
  obtain ⟨b₁,hb₁,hn₁,hd⟩ := static_vector A Dt he (fun i u => (RowFamily.extend A Dt i).real u)
    hreg hE hT hB hb hm hU hΔ hs hψ₀ hk hL Z hZ hφ
  exact ⟨b₁,_,hb₁,hn₁,hw,hd⟩

open SineSymbol Riemann in
/-- The sine comparison for the static frequency and the spectral law localized by a hat in the
phase at zero rapidity. The degree `L` of the polynomial in the row at zero rapidity has to be at
least twice the largest time. -/
theorem static_sine (hF : Canonical hS D F) (hT : F.spectrum T)
    (he : ‖cellCharge hS D hc g v‖ = 1) {W : Fusion.Family d} {J : ℂ}
    (hw : WeightLaw (tiltWeight F T hc) W 0 J) :
    ∃ Cr δr Cs : ℝ, 0 < δr ∧ 0 ≤ Cr ∧ 0 ≤ Cs ∧ ∀ (_ : DoubleRows hS D (registers F) hc g v)
      (A : Model g.equilibrium (X.family hv).operators ρ)
      (Dt : Transform ρ (cellCharge hS D hc g v)) (C : Cutoff)
      {M U Tw Bw Δ δ k₀ hψ Tap : ℝ} {q K L rr : ℕ},
      (∀ i, RegularRow (cyclicLaw ρ (cellCharge hS D hc g v)) (RowFamily.extend A Dt i).F) →
      (∀ i ∈ rowSupport d M,
        PhaseEnergy (cyclicLaw ρ (cellCharge hS D hc g v)) (RowFamily.extend A Dt i).F Tw Bw) →
      0 ≤ Tw → 1 ≤ Bw →
      BandBound M U q (bandDensity (tiltWeight F T hc) W 0 C M) → 2 ≤ M → 0 ≤ U → 0 ≤ Δ →
      0 < δ → (∀ i ∈ rowSupport d M, ∀ k ∈ Finset.range (2*K),
        |δ⁻¹ * cell (bandDensity (tiltWeight F T hc) W 0 C M) Δ K i k| ≤ 1) →
      0 < hψ → |k₀| + hψ ≤ Real.pi → 2*δ⁻¹ ≤ L →
      ThermalTransport.Supported (spinDensity (cellSpin ((spin hS D).act v) m)) rr →
      1/2 < Tap → Tap < 1 →
      1 - Tap ≤ δr / (1 + sumBound (hS:=hS) (D:=D) (hc:=hc) (v:=v) Cs M
        (L + (rowSupport d M).card * (2*K)) rr
        ((2*L+1)*hψ * Real.exp (δ⁻¹ * ∑ i ∈ rowSupport d M, ∑ k ∈ Finset.range (2*K),
            |cell (bandDensity (tiltWeight F T hc) W 0 C M) Δ K i k|) *
          max 1 ‖spinDensity (cellSpin ((spin hS D).act v) m)‖))^2 →
      RowSum.SineComparison ((cyclicLaw ρ (cellCharge hS D hc g v)).withDensity
          (fun w => A.rowBump (site,0) k₀ hψ w))
        (fun j => (RowFamily.extend A Dt j).F) site unitFlow (tiltWeight F T hc) W 0 C M Tap δ
        ((∑ i ∈ rowSupport d M, ∫ x, |RowSum.g W 0 i x * (1+|x|)|) *
          (2 * Real.sqrt (4 * bound (cyclicLaw ρ (cellCharge hS D hc g v)) 0 1
              (bandDensity (tiltWeight F T hc) W 0 C M) M Bw Δ K 0 δ⁻¹ +
              2 * (8 / (Real.pi * hψ) * ((4:ℝ)/((L:ℝ)+1)))^2) +
            Cr * (2 + Real.sqrt (4 * bound (cyclicLaw ρ (cellCharge hS D hc g v)) 0 1
              (bandDensity (tiltWeight F T hc) W 0 C M) M Bw Δ K 0 δ⁻¹ +
              2 * (8 / (Real.pi * hψ) * ((4:ℝ)/((L:ℝ)+1)))^2)) *
            (1 + sumBound (hS:=hS) (D:=D) (hc:=hc) (v:=v) Cs M
              (L + (rowSupport d M).card * (2*K)) rr
              ((2*L+1)*hψ * Real.exp (δ⁻¹ * ∑ i ∈ rowSupport d M, ∑ k ∈ Finset.range (2*K),
                  |cell (bandDensity (tiltWeight F T hc) W 0 C M) Δ K i k|) *
                max 1 ‖spinDensity (cellSpin ((spin hS D).act v) m)‖))^2 * (1 - Tap))) := by
  obtain ⟨Cr,δr,Cs,hδr,hCr,hCs,hmain⟩ := X.sine_of_approx (Ω := Ω) (ρ := ρ) hF hT hv he hw
  refine ⟨Cr,δr,Cs,hδr,hCr,hCs,?_⟩
  intro Y A Dt C M U Tw Bw Δ δ k₀ hψ Tap q K L rr hreg hE hTw hB hb hm hU hΔ hδ hs hψ₀ hk hL hrr
    hT₁ hT₂ hT₃
  refine hmain Y A Dt (A.rowBump_measurable (site,(0:ℝ)) k₀ hψ)
    (fun w => A.rowBump_le_one (site,(0:ℝ)) hψ₀ w) C (by linarith)
    (by positivity) (by positivity) hrr ?_ hT₁ hT₂ hT₃
  intro t ht Z hZ
  have htt : |t| ≤ δ⁻¹ := by rw [abs_of_nonneg ht.1]; exact ht.2
  have hs' : ∀ i ∈ rowSupport d M, ∀ k ∈ Finset.range (2*K),
      |t * cell (bandDensity (tiltWeight F T hc) W 0 C M) Δ K i k| ≤ 1 := by
    intro i hi k hk
    refine le_trans ?_ (hs i hi k hk)
    rw [abs_mul,abs_mul,abs_of_pos (inv_pos.mpr hδ)]
    exact mul_le_mul_of_nonneg_right htt (abs_nonneg _)
  obtain ⟨b₁,b₂,h₁,h₂,h₃,h₄⟩ := static_approx X hv A he Dt (k₀ := k₀) hreg hE hTw hB hb
    hm hU hΔ hs' hψ₀ hk (by linarith) hrr Z (fun w => by rw [hZ w]; rfl)
  refine ⟨b₁,b₂,h₁,h₂,h₃.mono le_rfl ?_ le_rfl,h₄.trans (Real.sqrt_le_sqrt ?_)⟩
  · gcongr
    exact productWeight_le htt
  · have := bound_mono (μ := cyclicLaw ρ (cellCharge hS D hc g v)) (c := 0) (r := 1)
      (b := bandDensity (tiltWeight F T hc) W 0 C M) (M := M) (K := K) hB le_rfl hΔ htt
    linarith

end Rows

end Kpz.ThermalPressure.Kernel

end Static
