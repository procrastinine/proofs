import Kpz.ThermalPressure.ThermalPulse
import Kpz.ThermalDefect.RectangularGradient

/-!
# The width of the limiting profile

The factor of the space coordinate in the limit of the phase is the
derivative of the speed in the direction of exchange, which is the
susceptibility in units of its value in the trace state. The factor of the
time coordinate is the speed itself. For the exchange interaction it is the
integral of the space factor over the inverse temperature, and it vanishes
only at infinite temperature.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalState.Fusion Kpz.ThermalDefect.Slots Kpz.Profile
open Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile.Scatter
open Kpz.Profile.Scatter.RectangleModule Kpz.Profile.Scatter.Cell MeasureTheory
open Kpz.ThermalPressure.Pulse SchwartzMap
open scoped Topology ContDiff

namespace Kpz.ThermalPressure.Kernel

section General
variable {n d p m : ℕ} [NeZero d] [NeZero p] [NeZero m] {S : Kpz.LaxFamily.Setting n d}
  (hS : IsDefiningSU S) {site : RowIndex d}
  (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)) {c : Flows}
  (hc : Periodic.width c + 1 ≤ m)

/-- The coefficient of the momentum weight is the derivative of the speed. -/
theorem flowFactor_speed {e : Flows} (h₁ : Periodic.width e + 1 ≤ m) :
    flowFactor site D hS hc h₁ = ThermalHierarchy.direction (Rectangular.K hS D) c e := by
  obtain ⟨v,hv,-⟩ := normal hS
  have hu := (spin hS D).act_ne_zero (spin_positive hS D) v hv
  have h := hierarchySpeed_line (chain hS D) v site hu (factor d)
    (affine (chain hS D) (point hc) (point h₁))
  exact (congrArg (fun f : ℝ → ℝ => deriv f 0) h).symm

/-- The coefficient of the time weight is the speed. -/
theorem timeFactor_speed :
    ThermalPressure.timeFactor site (chain hS D) (factor d) (point hc) 1 =
      Rectangular.K hS D c := by
  obtain ⟨v,hv,-⟩ := normal hS
  have hu := (spin hS D).act_ne_zero (spin_positive hS D) v hv
  have h := timeFactor_nonzero (chain hS D) site (factor d) (point hc) one_ne_zero
  rw [div_one] at h
  rw [h,← hierarchySpeed_eq (chain hS D) v (fits ((1:ℝ) • point hc)) site hu (factor d)]
  congr 1
  change (1:ℝ) • c = c
  rw [one_smul]

/-- The susceptibility is the derivative of the speed in the direction of exchange, times the
variance of the fundamental spin. -/
theorem chain_susceptibility {v : Fin n → ℝ} (hv : v ≠ 0) (x : Flows) :
    (chain hS D).susceptibility v x =
      ((∑ i, (v i)^2)/(d:ℝ))*ThermalHierarchy.direction (Rectangular.K hS D) x
        (ThermalHierarchy.axis 0) :=
  (hierarchySpeed_susceptibility (chain hS D) v site
    ((spin hS D).act_ne_zero (spin_positive hS D) v hv) (factor_rank hS)
    (adjoint hS) (spin_ratio hS D) x).symm

end General

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  (hS : IsDefiningSU S) {site : RowIndex d}
  (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)) {m : ℕ} [NeZero m] {c : Flows} (hc : Periodic.width c + 1 ≤ m)

/-- The speed of the spin as a function of the flows. -/
abbrev siteSpeed : Flows → ℝ := Rectangular.K hS D

/-- The square of the spin of the site in units of its value for the fundamental spin. It is the
value of the space factor and of the time factor of exchange at infinite temperature. -/
abbrev siteRatio (site : RowIndex d) : ℝ := (Fusion.ratio d (site.1.val+1) (site.2+1)).re

omit [NeZero d] in
lemma siteRatio_fundamental (hd : 0 < d-1) : siteRatio (((⟨0,hd⟩,0)) : RowIndex d) = 1 := by
  have h₁ : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have h₂ : (d:ℝ)^2 - 1 ≠ 0 := by nlinarith
  have he : Fusion.ratio d (0+1) (0+1) = ((1:ℝ):ℂ) := by
    unfold Fusion.ratio Fusion.area
    have h₃ : ((d:ℂ)^2 - 1) ≠ 0 := by exact_mod_cast h₂
    push_cast
    field_simp
    ring
  change (Fusion.ratio d (0+1) (0+1)).re = 1
  rw [he,Complex.ofReal_re]

/-- The derivative of the speed in the direction of exchange, at the flow `x`. -/
def spaceRate (x : Flows) : ℝ :=
  ThermalHierarchy.direction (siteSpeed hS D) x (ThermalHierarchy.axis 0)

lemma spaceRate_pos (x : Flows) : 0 < spaceRate hS D x :=
  (regularity hS D).2.2.2 x

/-- The space factor for exchange at the inverse temperature `b`. -/
def spaceFactor (b : ℝ) : ℝ := spaceRate hS D (Finsupp.single 0 b)

/-- The time factor for exchange at the inverse temperature `b`. -/
def timeSpeed (b : ℝ) : ℝ := siteSpeed hS D (Finsupp.single 0 b)

lemma spaceFactor_pos (b : ℝ) : 0 < spaceFactor hS D b := spaceRate_pos hS D _

lemma timeSpeed_zero : timeSpeed hS D 0 = 0 := by
  unfold timeSpeed
  rw [Finsupp.single_zero]
  exact (regularity hS D).2.1

lemma spaceFactor_zero : spaceFactor hS D 0 = siteRatio site := by
  unfold spaceFactor spaceRate
  rw [Finsupp.single_zero]
  refine ((regularity hS D).2.2.1
    (ThermalHierarchy.axis 0)).trans ?_
  rw [ThermalHierarchy.axis,Finsupp.single_eq_same,mul_one]

lemma timeSpeed_smooth : ContDiff ℝ ∞ (timeSpeed hS D) := by
  have h := (regularity hS D).1
    (Finsupp.lsingle (R := ℝ) (M := ℝ) 0) 0
  have he : timeSpeed hS D = fun b : ℝ => siteSpeed hS D (0 + Finsupp.lsingle (R := ℝ) 0 b) := by
    funext b
    unfold timeSpeed
    rw [zero_add]
    rfl
  rw [he]
  exact h

lemma timeSpeed_deriv (b : ℝ) : HasDerivAt (timeSpeed hS D) (spaceFactor hS D b) b := by
  have h := ((timeSpeed_smooth hS D).differentiable (by simp)).differentiableAt (x := b)
  have h₁ : spaceFactor hS D b = deriv (timeSpeed hS D) b := by
    unfold spaceFactor spaceRate ThermalHierarchy.direction
    have h₂ : (fun t : ℝ => siteSpeed hS D (Finsupp.single 0 b + t • ThermalHierarchy.axis 0)) =
        fun t => timeSpeed hS D (b+t) := by
      funext t
      unfold timeSpeed ThermalHierarchy.axis
      rw [Finsupp.smul_single,smul_eq_mul,mul_one,← Finsupp.single_add]
    rw [h₂,deriv_comp_const_add,add_zero]
  rw [h₁]
  exact h.hasDerivAt

lemma spaceFactor_continuous : Continuous (spaceFactor hS D) := by
  have h : spaceFactor hS D = deriv (timeSpeed hS D) :=
    funext fun b => (timeSpeed_deriv hS D b).deriv.symm
  rw [h]
  exact (timeSpeed_smooth hS D).continuous_deriv (by simp)

/-- **The time factor is the integral of the space factor over the inverse temperature.** -/
theorem timeSpeed_integral (b : ℝ) : timeSpeed hS D b = ∫ s in (0:ℝ)..b, spaceFactor hS D s := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => timeSpeed_deriv hS D s)
    ((spaceFactor_continuous hS D).intervalIntegrable _ _),timeSpeed_zero,sub_zero]

lemma timeSpeed_ne {b : ℝ} (hb : b ≠ 0) : timeSpeed hS D b ≠ 0 := by
  have hmono : StrictMono (timeSpeed hS D) := strictMono_of_deriv_pos fun s => by
    rw [(timeSpeed_deriv hS D s).deriv]; exact spaceFactor_pos hS D s
  rw [← timeSpeed_zero hS D]
  exact hmono.injective.ne hb

/-- The variance of the fundamental spin in the trace state. -/
def spinVariance (d : ℕ) (v : Fin n → ℝ) : ℝ := (∑ i, (v i)^2)/(d:ℝ)

/-- The susceptibility is the space factor times the variance of the fundamental spin in the trace
state. -/
theorem susceptibility_factor {v : Fin n → ℝ} (hv : v ≠ 0) (x : Flows) :
    (chain hS D).susceptibility v x =
      spinVariance d v*spaceRate hS D x :=
  chain_susceptibility hS D hv _

omit [NeZero d] in
lemma unit_act (v : Fin n → ℝ) : (unitScale S.V).act v = S.V.act (Real.sqrt 2 • v) := by
  rw [LaxFamily.Rep.act_smul]
  simp only [unitScale,LaxFamily.Rep.scale,LaxFamily.Rep.act,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

omit [NeZero d] in
include hS in
lemma charge_variance (v : Fin n → ℝ) :
    CurrentBound.chi (S.V.act (Real.sqrt 2 • v)) = spinVariance d v := by
  rw [← unit_act,spinVariance,← Rectangular.chi hS v]
  unfold CurrentBound.chi ntr
  rw [Fintype.card_fin,inv_mul_eq_div,Complex.div_natCast_re]

/-- The mean of the space factor between infinite temperature and the inverse temperature `b`. -/
def timeMean (b : ℝ) : ℝ := ∫ x in (0:ℝ)..1, spaceFactor hS D (x*b)

lemma timeMean_pos (b : ℝ) : 0 < timeMean hS D b :=
  intervalIntegral.intervalIntegral_pos_of_pos
    (((spaceFactor_continuous hS D).comp (continuous_id.mul continuous_const)).intervalIntegrable _ _)
    (fun _ => spaceFactor_pos hS D _) zero_lt_one

lemma timeMean_zero : timeMean hS D 0 = siteRatio site := by
  unfold timeMean
  simp only [mul_zero,spaceFactor_zero,intervalIntegral.integral_const,sub_zero,smul_eq_mul,one_mul]

lemma timeMean_speed {b : ℝ} (hb : b ≠ 0) : timeMean hS D b = timeSpeed hS D b*b⁻¹ := by
  unfold timeMean
  rw [intervalIntegral.integral_comp_mul_right _ hb,zero_mul,one_mul,timeSpeed_integral,smul_eq_mul,
    mul_comm]

/-- The ratio of the scale of the thermal profile to the scale of the profile of the fundamental
exchange chain in the trace state. -/
def profileScale (b : ℝ) : ℝ := timeMean hS D b^(2/3:ℝ)/spaceFactor hS D b

/-- The signed time factor of the flow `c` at the inverse temperature `b`. It is the quotient
`K(b c)/b` and, at infinite temperature, its limit, a multiple of the coefficient `c 0` of
exchange. -/
def flowTime (c : Flows) (b : ℝ) : ℝ := if b = 0 then siteRatio site * c 0 else siteSpeed hS D (b • c)/b

lemma flowTime_zero (c : Flows) : flowTime hS D c 0 = siteRatio site * c 0 := ite_eq_left rfl

lemma flowTime_ne (c : Flows) {b : ℝ} (hb : b ≠ 0) :
    flowTime hS D c b = siteSpeed hS D (b • c)/b := ite_eq_right hb

/-- The ratio of the scale of the profile of the flow `c` at the inverse temperature `b` to the
scale of the profile of the fundamental exchange chain in the trace state. -/
def flowScale (c : Flows) (b : ℝ) : ℝ := |flowTime hS D c b|^(2/3:ℝ)/spaceRate hS D (b • c)

lemma flowScale_pos {c : Flows} {b : ℝ} (h : flowTime hS D c b ≠ 0) : 0 < flowScale hS D c b :=
  div_pos (Real.rpow_pos_of_pos (abs_pos.mpr h) _) (spaceRate_pos hS D _)

lemma flowTime_factor (b : ℝ) :
    ThermalPressure.timeFactor site
      (chain hS D) (factor d) (point hc) b =
        flowTime hS D c b := by
  rcases eq_or_ne b 0 with rfl | hb
  · rw [timeFactor_zero,flowTime_zero]
  obtain ⟨v,hv,-⟩ := normal hS
  have hu := (spin hS D).act_ne_zero
    (spin_positive hS D) v hv
  rw [timeFactor_nonzero _ site (factor d) (point hc) hb,
    ← hierarchySpeed_eq _ v (fits (b • point hc)) site hu (factor d),
    flowTime_ne hS D c hb]
  rfl

/-- The time factor is an analytic function of the inverse temperature, also at zero, and it
decreases strictly unless the flow vanishes. -/
theorem flowTime_analytic {c : Flows} (h₀ : c ≠ 0) :
    AnalyticOnNhd ℝ (flowTime hS D c) Set.univ ∧ ∀ b, deriv (flowTime hS D c) b < 0 := by
  have hc : Periodic.width c + 1 ≤ Periodic.width c + 1 := le_rfl
  have hx : point hc ≠ 0 := fun h => h₀ (congrArg Subtype.val h)
  have he := funext fun b => flowTime_factor hS D hc b
  obtain ⟨h₁,h₂,-⟩ := temperature hS D hx
  rw [← he]
  exact ⟨h₁,h₂⟩

/-- **The exceptional temperatures.** The time factor of a nonzero flow vanishes at no more than
one inverse temperature. If the flow has no exchange term, this is the inverse temperature
zero. -/
theorem flowTime_zeros {c : Flows} (h₀ : c ≠ 0) :
    (∀ b b' : ℝ, flowTime hS D c b = 0 → flowTime hS D c b' = 0 → b' = b) ∧
    (c 0 = 0 → ∀ b : ℝ, flowTime hS D c b = 0 ↔ b = 0) := by
  have hc : Periodic.width c + 1 ≤ Periodic.width c + 1 := le_rfl
  have hx : point hc ≠ 0 := fun h => h₀ (congrArg Subtype.val h)
  obtain ⟨-,-,h₁,h₂⟩ := temperature hS D hx
  refine ⟨fun b b' h h' => ?_,fun h b => ?_⟩
  · rw [← flowTime_factor hS D hc] at h h'
    exact ((h₂ b h).1 b').mp h'
  · rw [← flowTime_factor hS D hc]
    exact h₁ h b

/-- The scale of exchange is the scale of its flow. -/
lemma flowScale_exchange (b : ℝ) :
    flowScale hS D (Finsupp.single 0 1) b = profileScale hS D b := by
  have h₁ : b • (Finsupp.single 0 1 : Flows) = Finsupp.single 0 b := by
    rw [Finsupp.smul_single,smul_eq_mul,mul_one]
  have h₂ : flowTime hS D (Finsupp.single 0 1) b = timeMean hS D b := by
    rcases eq_or_ne b 0 with rfl | hb
    · rw [flowTime_zero,timeMean_zero,Finsupp.single_eq_same,mul_one]
    rw [timeMean_speed hS D hb,flowTime_ne hS D _ hb,h₁,div_eq_mul_inv]
    rfl
  rw [flowScale,h₂,h₁,abs_of_pos (timeMean_pos hS D b)]
  rfl

lemma profileScale_pos (b : ℝ) : 0 < profileScale hS D b :=
  div_pos (Real.rpow_pos_of_pos (timeMean_pos hS D b) _) (spaceFactor_pos hS D b)

/-- At infinite temperature the scale is the inverse cube root of the square of the spin. -/
lemma profileScale_zero : profileScale hS D 0 = siteRatio site^(-(1/3):ℝ) := by
  have h : 0 < siteRatio site := ratio_pos site
  rw [profileScale,timeMean_zero,spaceFactor_zero]
  nth_rewrite 2 [← Real.rpow_one (siteRatio site)]
  rw [← Real.rpow_sub h]
  norm_num

end Kernel

namespace Pulse

/-- A test function on a dilated line. -/
def dilate (r : ℝ) (hr : r ≠ 0) (φ : 𝓢(ℝ,ℂ)) : 𝓢(ℝ,ℂ) :=
  compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 r hr)) φ

lemma dilate_apply (r : ℝ) (hr : r ≠ 0) (φ : 𝓢(ℝ,ℂ)) (x : ℝ) : dilate r hr φ x = φ (x*r) := rfl

lemma first_dilate (r : ℝ) (hr : r ≠ 0) (φ : 𝓢(ℝ,ℂ)) (x : ℝ) :
    first (dilate r hr φ) x = r*first φ (x*r) := by
  have h₁ := hasDeriv (dilate r hr φ) x
  have h₂ := (hasDeriv φ (x*r)).scomp x ((hasDerivAt_id x).mul_const r)
  have h₃ := h₁.unique (h₂.congr_of_eventuallyEq (Eventually.of_forall fun y => rfl))
  rw [h₃]
  simp

lemma second_dilate (r : ℝ) (hr : r ≠ 0) (φ : 𝓢(ℝ,ℂ)) (x : ℝ) :
    first (first (dilate r hr φ)) x = r^2*first (first φ) (x*r) := by
  have h₁ := hasDeriv (first (dilate r hr φ)) x
  have h₂ := ((hasDeriv (first φ) (x*r)).scomp x ((hasDerivAt_id x).mul_const r)).const_mul (r:ℂ)
  have h₃ := h₁.unique (h₂.congr_of_eventuallyEq
    (Eventually.of_forall fun y => first_dilate r hr φ y))
  rw [h₃]
  simp
  ring

end Pulse

namespace Kernel

/-- The limiting phase is a dilation of the limiting phase of the exchange chain in the trace
state. -/
lemma thermalShape_dilate (Γ : ℝ → ℝ) (χ : ℝ) {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0) (x : ℝ) :
    thermalShape Γ χ a b (x*(|b|^(2/3:ℝ)/a)) = χ*|b|^(2/3:ℝ)*phaseShape Γ x := by
  have hr : 0 < |b|^(2/3:ℝ) := Real.rpow_pos_of_pos (abs_pos.mpr hb) _
  unfold thermalShape scaledGamma phaseShape
  have h₁ : a*(x*(|b|^(2/3:ℝ)/a)) = x*|b|^(2/3:ℝ) := by field_simp
  rw [h₁,mul_div_cancel_right₀ _ hr.ne',abs_mul,abs_of_pos hr]
  ring

/-- The pairing of the limiting phase of the thermal chain with a test. -/
theorem thermal_pairing {d : ℕ} [NeZero d] [NeZero (d-1)] {q : Matrix (Fin d) (Fin d) ℂ}
    {Γ : ℝ → ℝ} (hΓ : StrongLimit q Γ) (hd : 2 ≤ d) (hq : qᴴ = q) (h₀ : q ≠ 0)
    (ht : trace q = 0) (χ : ℝ) {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0) (φ : 𝓢(ℝ,ℂ))
    (hr : |b|^(2/3:ℝ)/a ≠ 0) :
    ∫ x, first (first φ) x*(thermalShape Γ χ a b x:ℂ) =
      ((χ*a:ℝ):ℂ)*testLimit Γ (dilate (|b|^(2/3:ℝ)/a) hr φ) := by
  obtain ⟨r,hrd⟩ : ∃ r, r = |b|^(2/3:ℝ)/a := ⟨_,rfl⟩
  have hb₀ : 0 < |b|^(2/3:ℝ) := Real.rpow_pos_of_pos (abs_pos.mpr hb) _
  have hr₀ : 0 < r := by rw [hrd]; positivity
  have h₁ := Measure.integral_comp_mul_right
    (fun x => first (first φ) x*(thermalShape Γ χ a b x:ℂ)) r
  rw [← phase_pairing hΓ hd hq h₀ ht]
  simp only [← hrd,second_dilate]
  have h₂ (x : ℝ) : first (first φ) (x*r)*(thermalShape Γ χ a b (x*r):ℂ) =
      ((χ*|b|^(2/3:ℝ)/r^2:ℝ):ℂ)*((r:ℂ)^2*first (first φ) (x*r)*(phaseShape Γ x:ℂ)) := by
    rw [hrd,thermalShape_dilate Γ χ ha hb,← hrd]
    have : (r:ℂ) ≠ 0 := by exact_mod_cast hr₀.ne'
    push_cast
    field_simp
  simp only [h₂] at h₁
  rw [integral_const_mul,abs_of_pos (inv_pos.mpr hr₀),Complex.real_smul] at h₁
  have h₃ : (r:ℂ) ≠ 0 := by exact_mod_cast hr₀.ne'
  have h₄ : χ*a = r*(χ*|b|^(2/3:ℝ)/r^2) := by
    rw [hrd]; field_simp
  rw [h₄,Complex.ofReal_mul,mul_assoc,h₁,Complex.ofReal_inv,← mul_assoc,mul_inv_cancel₀ h₃,one_mul]

end Kpz.ThermalPressure.Kernel
