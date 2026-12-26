import Kpz.ThermalPressure.ThermalPhase
import Kpz.ThermalPressure.TracePulse
import Kpz.ThermalPressure.PulseRate
import Kpz.ThermalPressure.SitePhase
import Kpz.ThermalPressure.FlowMotion

/-!
# The two-point function of the thermal chain on the scale of the profile

The two-point function of the spin of a rectangular site is the second
difference of the phase in the site. The limit of the phase therefore gives
the limit of the two-point function against every Schwartz function.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalState.Fusion Kpz.ThermalDefect.Slots Kpz.Profile
open Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile.Scatter
open Kpz.Profile.Scatter.RectangleModule Kpz.Profile.Scatter.Cell MeasureTheory
open Kpz.ThermalPressure.Origin Kpz.ThermalPressure.Pulse SchwartzMap
open scoped Topology ComplexConjugate InnerProductSpace

namespace Kpz.ThermalPressure.Kernel
open Joint Joint.RowFamily HalfLine

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  {hS : IsDefiningSU S} {site : RowIndex d}
  {D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)} {m : ℕ} [NeZero m] {c κ : Flows} {hc : Periodic.width c + 1 ≤ m}
  {F : PhysicalFamily (square D hS (rank_bound site)) site}
  {g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1}
  {v : Fin n → ℝ} {T : Fusion.AtomTable}

/-- The spin at the site `x` as a vector of the thermal representation. -/
def siteSpin (hS : IsDefiningSU S)
    (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)) (hc : Periodic.width c + 1 ≤ m) {β : ℝ}
    (g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) β)
    (v : Fin n → ℝ) (x : ℤ) : g.form.H :=
  g.form.embed (siteVector (m := m)
    ((spin hS D).act v) x)

/-- The two-point function of the spin at the distance `x` and the time `t`. -/
def siteCorrelation (hS : IsDefiningSU S)
    (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)) (hc : Periodic.width c + 1 ≤ m) {β : ℝ}
    (g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) β)
    (v : Fin n → ℝ) (t : ℝ) (x : ℤ) : ℝ :=
  (⟪siteSpin hS D hc g v 0,g.form.U t (siteSpin hS D hc g v x)⟫_ℂ).re

/-- The two-point function of the spin for the dynamics of a second flow. -/
def Motion.correlation
    {X : FamilyRows hS D F hc g v} (Y : Motion X κ)
    (t : ℝ) (x : ℤ) : ℝ := (⟪siteSpin hS D hc g v 0,Y.E.U t (siteSpin hS D hc g v x)⟫_ℂ).re

lemma cellCharge_sum : cellCharge hS D hc g v =
    ∑ a : Fin m, siteSpin hS D hc g v (a.val:ℤ) := by
  unfold cellCharge siteSpin
  rw [cell_siteVector,map_sum]

/-- The spins of the sites are translated by the row at zero rapidity. -/
lemma site_sequence
    {X : FamilyRows hS D F hc g v} (hv : v ≠ 0)
    (Y : Motion X κ) :
    Sites Y.E (X.family hv).operators (site,(0:ℝ)) m
      (siteSpin hS D hc g v) where
  row x := row_shift hS D X _ x
  cell x := by
    rw [Y.shift]
    exact (g.form.T_embed (-1) _).trans (congrArg g.form.embed
      ((translate_siteVector _ x (-1)).trans (congrArg (siteVector _) (by ring))))
  core x := Y.core _

/-- The limit of the phase of the thermal dynamics at time one. -/
def thermalShape (Γ : ℝ → ℝ) (χ a b x : ℝ) : ℝ := χ*((|a*x| + scaledGamma Γ b (a*x))/2)

lemma thermalShape_even (Γ : ℝ → ℝ) (χ a b x : ℝ) :
    thermalShape Γ χ a b (-x) = thermalShape Γ χ a b x := by
  unfold thermalShape scaledGamma
  rw [mul_neg,abs_neg,neg_div,gamma_even Γ]

lemma thermalShape_continuous {Γ : ℝ → ℝ} (hi : Integrable Γ) (he : Function.Even Γ)
    (χ a b : ℝ) : Continuous (thermalShape Γ χ a b) := by
  have h := gamma_continuous hi he
  unfold thermalShape scaledGamma
  exact continuous_const.mul (((continuous_const.mul continuous_id).abs.add
    (continuous_const.mul (h.comp ((continuous_const.mul continuous_id).div_const _)))).div_const 2)

lemma cos_holder (u v : ℝ) : |Real.cos u - Real.cos v| ≤ 2*Real.sqrt |u-v| := by
  have h₁ := Real.abs_cos_sub_cos_le u v
  have hs := Real.sq_sqrt (abs_nonneg (u-v))
  have hs₀ := Real.sqrt_nonneg |u-v|
  rcases le_total (Real.sqrt |u-v|) 1 with h | h
  · nlinarith
  · have h₂ : |Real.cos u - Real.cos v| ≤ 2 := (abs_sub _ _).trans (by
      linarith [Real.abs_cos_le_one u,Real.abs_cos_le_one v])
    linarith

/-- The limiting phase is Hölder continuous of order one half. -/
lemma gamma_holder {q : Matrix (Fin d) (Fin d) ℂ} {Γ : ℝ → ℝ} (hΓ : StrongLimit q Γ)
    (hd₂ : 2 ≤ d) (hq : qᴴ = q) (hq₀ : q ≠ 0) (hqt : trace q = 0) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ x y, |gamma Γ x - gamma Γ y| ≤ H*Real.sqrt |x-y| := by
  obtain ⟨A,hA,hu⟩ := hΓ.bounded hd₂ hq hq₀ hqt
  have hi := hΓ.integrable hd₂ hq hq₀ hqt
  have hw : Integrable fun p : ℝ => Real.sqrt |p| * |Γ p| := by
    have h₁ := (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3/2)
      (by norm_num)).const_mul (2*(A+2))
    refine h₁.mono' (((continuous_abs.sqrt).mul hΓ.continuous.abs).aestronglyMeasurable)
      (ae_of_all _ fun p => ?_)
    have h₂ : 0 ≤ Γ p := hΓ.nonneg p
    have h₃ : p^2*Γ p ≤ 2 := by
      have := (abs_le.mp (hΓ.response_bounds hd₂ hq hq₀ hqt p)).1
      unfold Kpz.Profile.response at this
      linarith
    obtain ⟨w,hw⟩ : ∃ w, w = 1+|p| := ⟨_,rfl⟩
    have hw₀ : 0 < w := by rw [hw]; positivity
    have h₄ : w^2*Γ p ≤ 2*(A+2) := by
      have h₅ : w^2 ≤ 2*(1+p^2) := by rw [hw]; nlinarith [sq_abs p,sq_nonneg (|p|-1)]
      calc _ ≤ 2*(1+p^2)*Γ p := mul_le_mul_of_nonneg_right h₅ h₂
        _ = 2*(Γ p+p^2*Γ p) := by ring
        _ ≤ _ := by linarith [hu p]
    have h₅ : Real.sqrt |p| ≤ w^(1/2:ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt (by rw [hw]; linarith)
    have h₆ : w^(1/2:ℝ) = w^(-(3/2):ℝ)*w^2 := by
      rw [← Real.rpow_two,← Real.rpow_add hw₀]; norm_num
    rw [abs_of_nonneg h₂,Real.norm_of_nonneg (by positivity),Real.norm_eq_abs,← hw]
    calc _ ≤ w^(1/2:ℝ)*Γ p := mul_le_mul_of_nonneg_right h₅ h₂
      _ = w^(-(3/2):ℝ)*(w^2*Γ p) := by rw [h₆]; ring
      _ ≤ w^(-(3/2):ℝ)*(2*(A+2)) := mul_le_mul_of_nonneg_left h₄ (by positivity)
      _ = _ := mul_comm _ _
  refine ⟨2*(∫ p, Real.sqrt |p| * |Γ p|)/Real.pi,by positivity,fun x y => ?_⟩
  have hci (x : ℝ) : Integrable fun p => Real.cos (x*p)*Γ p :=
    hi.bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun p => Real.abs_cos_le_one _)
  rw [gamma_eq,gamma_eq,← sub_div,abs_div,abs_of_pos Real.pi_pos,div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ Real.pi_pos.le
  rw [← integral_sub (hci x) (hci y),← Real.norm_eq_abs,
    show 2*(∫ p, Real.sqrt |p| * |Γ p|)*Real.sqrt |x-y| =
      (2*Real.sqrt |x-y|)*∫ p, Real.sqrt |p| * |Γ p| by ring,← integral_const_mul]
  refine norm_integral_le_of_norm_le (hw.const_mul _) (ae_of_all _ fun p => ?_)
  rw [← sub_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  have h₁ := cos_holder (x*p) (y*p)
  rw [← sub_mul,abs_mul,Real.sqrt_mul (abs_nonneg _)] at h₁
  calc _ ≤ 2*(Real.sqrt |x-y| * Real.sqrt |p|)*|Γ p| :=
        mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)
    _ = _ := by ring

/-- The size and the modulus of continuity of the limiting phase, uniformly over a bounded range
of times. -/
lemma thermalShape_bound {q : Matrix (Fin d) (Fin d) ℂ} {Γ : ℝ → ℝ} (hΓ : StrongLimit q Γ)
    (hd₂ : 2 ≤ d) (hq : qᴴ = q) (hq₀ : q ≠ 0) (hqt : trace q = 0) (χ a T : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ b, |b| ≤ T → (∀ x, |thermalShape Γ χ a b x| ≤ B*(1+|x|)) ∧
      ∀ x y, |x-y| ≤ 1 → |thermalShape Γ χ a b x - thermalShape Γ χ a b y| ≤
        B*Real.sqrt |x-y| := by
  have hi := hΓ.integrable hd₂ hq hq₀ hqt
  obtain ⟨H,hH,hhol⟩ := gamma_holder hΓ hd₂ hq hq₀ hqt
  obtain ⟨D,hD⟩ : ∃ D, D = (∫ p, |Γ p|)/Real.pi := ⟨_,rfl⟩
  have hb (x) : |gamma Γ x| ≤ D := hD ▸ gamma_bound hi x
  have hD₀ : 0 ≤ D := (abs_nonneg _).trans (hb 0)
  obtain ⟨R,hR⟩ : ∃ R, R = |T|^(2/3:ℝ) := ⟨_,rfl⟩
  have hR₀ : 0 ≤ R := by rw [hR]; positivity
  refine ⟨|χ| * (|a| + R*D + H*Real.sqrt (R*|a|)),by positivity,fun b hbT => ?_⟩
  obtain ⟨r,hr⟩ : ∃ r, r = |b|^(2/3:ℝ) := ⟨_,rfl⟩
  have hr₀ : 0 ≤ r := by rw [hr]; positivity
  have hrR : r ≤ R := by
    rw [hr,hR]
    exact Real.rpow_le_rpow (abs_nonneg _) (hbT.trans (le_abs_self T)) (by norm_num)
  constructor
  · intro x
    unfold thermalShape scaledGamma
    rw [abs_mul,abs_div,abs_two,mul_assoc,← hr]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [div_le_iff₀ two_pos]
    refine (abs_add_le _ _).trans ?_
    rw [abs_abs,abs_mul,abs_mul r,abs_of_nonneg hr₀]
    have h₁ : r*|gamma Γ (a*x/r)| ≤ R*D := mul_le_mul hrR (hb _) (abs_nonneg _) hR₀
    have h₂ : 0 ≤ |a| * |x| := by positivity
    have h₃ : 0 ≤ R*D*|x| := by positivity
    have h₄ : 0 ≤ H*Real.sqrt (R*|a|) := by positivity
    have h₅ : 0 ≤ H*Real.sqrt (R*|a|)*|x| := by positivity
    have h₆ : 0 ≤ R*D := by positivity
    nlinarith [abs_nonneg a]
  · intro x y hxy
    have hs : |x-y| ≤ Real.sqrt |x-y| := by
      have h₁ := Real.sq_sqrt (abs_nonneg (x-y))
      have h₂ : Real.sqrt |x-y| ≤ 1 := Real.sqrt_le_one.mpr hxy
      nlinarith [Real.sqrt_nonneg |x-y|]
    have hg : |r*gamma Γ (a*x/r) - r*gamma Γ (a*y/r)| ≤
        H*Real.sqrt (R*|a|)*Real.sqrt |x-y| := by
      rcases hr₀.eq_or_lt with h₀ | h₀
      · rw [← h₀,zero_mul,zero_mul,sub_self,abs_zero]; positivity
      rw [← mul_sub,abs_mul,abs_of_pos h₀]
      have h₁ := hhol (a*x/r) (a*y/r)
      rw [← sub_div,← mul_sub,abs_div,abs_of_pos h₀] at h₁
      have h₂ : r*Real.sqrt (|a*(x-y)|/r) = Real.sqrt (r*|a|)*Real.sqrt |x-y| := by
        rw [← Real.sqrt_mul (by positivity),abs_mul]
        conv_lhs => rw [show r = Real.sqrt (r^2) from (Real.sqrt_sq h₀.le).symm]
        rw [← Real.sqrt_mul (by positivity),Real.sqrt_sq h₀.le]
        congr 1; field_simp
      calc _ ≤ r*(H*Real.sqrt (|a*(x-y)|/r)) := mul_le_mul_of_nonneg_left h₁ h₀.le
        _ = H*(Real.sqrt (r*|a|)*Real.sqrt |x-y|) := by rw [← h₂]; ring
        _ ≤ H*(Real.sqrt (R*|a|)*Real.sqrt |x-y|) := by gcongr
        _ = _ := by ring
    unfold thermalShape scaledGamma
    rw [← hr,← mul_sub,abs_mul,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← sub_div,abs_div,abs_two,div_le_iff₀ two_pos]
    have h₁ : |(|a*x| + r*gamma Γ (a*x/r)) - (|a*y| + r*gamma Γ (a*y/r))| ≤
        |a| * |x-y| + H*Real.sqrt (R*|a|)*Real.sqrt |x-y| := by
      rw [add_sub_add_comm]
      refine (abs_add_le _ _).trans (add_le_add ?_ hg)
      refine (abs_abs_sub_abs_le _ _).trans ?_
      rw [← mul_sub,abs_mul]
    have h₂ : |a| * |x-y| ≤ |a| * Real.sqrt |x-y| := mul_le_mul_of_nonneg_left hs (abs_nonneg _)
    have h₃ : 0 ≤ R*D*Real.sqrt |x-y| := by positivity
    have h₄ : 0 ≤ |a| * Real.sqrt |x-y| := by positivity
    have h₅ : 0 ≤ H*Real.sqrt (R*|a|)*Real.sqrt |x-y| := by positivity
    calc _ ≤ _ := h₁
      _ ≤ _ := by nlinarith

/-- **The two-point function on the scale of the profile, with a rate.** Tested against a Schwartz
function at the distance `N²` and the time `τN³`, the two-point function converges to the pairing
of the limiting phase with the second derivative of the test. The error is a power of `N`,
uniformly over bounded `τ`. -/
theorem thermal_rate [NeZero (d-1)] (hd₂ : 2 ≤ d)
    {q : Matrix (Fin d) (Fin d) ℂ} {Γ : ℝ → ℝ} (hΓ : StrongLimit q Γ) (hq : qᴴ = q) (hq₀ : q ≠ 0)
    (hqt : trace q = 0)
    (hF : Canonical hS D F)
    (hE : IsExterior hS D F) (hT : F.spectrum T)
    (hκ : Periodic.width κ + 1 ≤ m)
    (ϑ : TimeWeight F T hc κ)
    (X : FamilyRows hS D F hc g v) (hv : v ≠ 0)
    (h₁ : Periodic.width unitFlow + 1 ≤ m)
    (hR : DoubleRows.Separated (registers F) S v)
    (he : ‖cellCharge hS D hc g v‖ = 1) (Y : Motion X κ)
    (R : ℝ) (φ : 𝓢(ℝ,ℂ)) :
    ∃ B δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℝ in atTop, ∀ τ : ℝ, |τ| ≤ R →
      ‖(∑' x : ℤ, φ ((x:ℝ)/N^2)*(Y.correlation (τ*N^3) x:ℂ)) -
        ∫ x, first (first φ) x*(thermalShape Γ (chi (S.V.act (Real.sqrt 2 • v)))
          (siteSpace hS D hc h₁) (ϑ.J*τ) x:ℂ)‖ ≤ B*N^(-δ) := by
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
  obtain ⟨χ,hχ⟩ : ∃ χ, χ = chi (S.V.act (Real.sqrt 2 • v)) := ⟨_,rfl⟩
  obtain ⟨J₀,hJ₀⟩ : ∃ J, J = siteSpace hS D hc h₁ := ⟨_,rfl⟩
  obtain ⟨J₁,hJ₁⟩ : ∃ J, J = ϑ.J := ⟨_,rfl⟩
  rw [← hχ,← hJ₀,← hJ₁] at hlim ⊢
  have hi (t : ℝ) (x : ℤ) : Integrable (fun w => (1 - Real.cos (t*ω w + x*k w))/‖A.delta w‖^2)
      (cyclicLaw ρ (cellCharge hS D hc g v)) := by
    obtain ⟨N,hN,hN₀⟩ := (hlim.and (eventually_gt_atTop 0)).exists
    have h₂ := (hN (-(x:ℝ)/N^2) (t/N^3) A Dt k ω hωm hk hωκ).1
    refine h₂.congr (ae_of_all _ fun w => ?_)
    simp only
    rw [div_mul_cancel₀ _ (by positivity),div_mul_cancel₀ _ (by positivity)]
    congr 3; ring
  have hsite := site_sequence hv Y
  have hΓi := hΓ.integrable hd₂ hq hq₀ hqt
  have hΓe := hΓ.even hd₂ hq hq₀ hqt
  obtain ⟨B,hB,hbound⟩ := thermalShape_bound hΓ hd₂ hq hq₀ hqt χ J₀ (|J₁| * R)
  obtain ⟨B',hB',hrate⟩ := pulse_rate φ (a+1)
  refine ⟨B'*(K*(1+|R|)^a+B),min δ 1,lt_min hδ one_pos,?_⟩
  filter_upwards [hlim,eventually_ge_atTop (1:ℝ)] with N hN hN₁ τ hτ
  have hN₀ : 0 < N := by linarith
  obtain ⟨hbound,hhol⟩ := hbound (J₁*τ) (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hτ (abs_nonneg _))
  obtain ⟨W,hW⟩ : ∃ W : ℤ → ℝ, W = fun x =>
      Sites.phase ρ (cellCharge hS D hc g v) A.delta k ω (τ*N^3) x := ⟨_,rfl⟩
  have hres := hrate (W := W) (Φ := thermalShape Γ χ J₀ (J₁*τ)) (K := K*(1+|R|)^a+B)
    (δ := min δ 1) hN₁ (by positivity) (min_le_right _ _) (by positivity)
    (thermalShape_continuous hΓi hΓe χ J₀ (J₁*τ)) (fun x => ?_) (fun x y hxy => ?_) (fun x => ?_)
  · refine (le_of_eq (congrArg norm (congrArg (· - _) (tsum_congr fun x => ?_)))).trans hres
    rw [hW]
    simp only
    rw [← hdelta,hsite.difference A₂ cellCharge_sum hk₂ hω (by rw [hdelta]; exact hi) (τ*N^3) x]
    rfl
  · refine (hbound x).trans ?_
    have h₂ : 1+|x| ≤ (1+|x|)^(a+1) :=
      le_self_pow₀ (by linarith [abs_nonneg x]) (Nat.succ_ne_zero a)
    exact mul_le_mul (le_add_of_nonneg_left (by positivity)) h₂ (by positivity) (by positivity)
  · exact (hhol x y hxy).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
      (Real.sqrt_nonneg _))
  · have h₂ := (hN (-((x:ℝ)/N^2)) τ A Dt k ω hωm hk hωκ).2
    obtain ⟨y,hy⟩ : ∃ y, y = (x:ℝ)/N^2 := ⟨_,rfl⟩
    have h₃ : (∫ w, (1 - Real.cos (τ*N^3*ω w - -((x:ℝ)/N^2)*N^2*k w))/‖A.delta w‖^2
        ∂cyclicLaw ρ (cellCharge hS D hc g v)) = W x := by
      rw [hW]
      unfold Sites.phase
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      simp only
      rw [neg_mul,div_mul_cancel₀ _ (by positivity),neg_mul,sub_neg_eq_add]
    rw [h₃,← hy] at h₂
    change |W x/N^2 - thermalShape Γ χ J₀ (J₁*τ) (-y)| ≤ _ at h₂
    rw [thermalShape_even,abs_neg] at h₂
    rw [← hy]
    have h₀ : N^(-δ) ≤ N^(-min δ 1) :=
      Real.rpow_le_rpow_of_exponent_le hN₁ (neg_le_neg (min_le_left _ _))
    refine h₂.trans (mul_le_mul ?_ h₀ (by positivity) (by positivity))
    have hτ' : |τ| ≤ |R| := hτ.trans (le_abs_self R)
    have h₄ : (1+|y|+|τ|)^a ≤ (1+|R|)^a*(1+|y|)^a := by
      have h₅ : 0 ≤ |R| * |y| := by positivity
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) a
    have h₅ : (1+|y|)^a ≤ (1+|y|)^(a+1) :=
      pow_le_pow_right₀ (by linarith [abs_nonneg y]) (Nat.le_succ a)
    calc _ ≤ K*((1+|R|)^a*(1+|y|)^a) := mul_le_mul_of_nonneg_left h₄ hK.le
      _ = (K*(1+|R|)^a)*(1+|y|)^a := by ring
      _ ≤ (K*(1+|R|)^a+B)*(1+|y|)^(a+1) :=
        mul_le_mul (le_add_of_nonneg_right hB) h₅ (by positivity) (by positivity)

/-- A bound by a negative power gives convergence. -/
lemma tendsto_of_rate {f : ℝ → ℂ} {z : ℂ} {B δ : ℝ} (hδ : 0 < δ)
    (h : ∀ᶠ N : ℝ in atTop, ‖f N - z‖ ≤ B*N^(-δ)) : Tendsto f atTop (𝓝 z) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (.of_forall fun _ => norm_nonneg _) h
    (by simpa using (tendsto_rpow_neg_atTop hδ).const_mul B)

end Kpz.ThermalPressure.Kernel
