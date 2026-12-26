import Kpz.ThermalPressure.KernelBall
import Kpz.ThermalPressure.BallPhase
import Kpz.ThermalPressure.StaticInterval

/-!
# Momentum and time frequency on balls of momenta

On the ball of radius `r` about zero momentum, the band approximations at a
cutoff scale `M ≤ 1/(2r)` agree with minus the site momentum and with the
time frequency, up to mean errors of order `M² r³` and `M r³`. The site
momentum is determined by the momentum of a cell only up to multiples of
`2π/m`, and the nonzero multiples have a spectral weight of order `r³`.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalState.Fusion Kpz.ThermalDefect.Slots Kpz.Profile
open Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile.Scatter
open Kpz.Profile.Scatter.RectangleModule Kpz.Profile.Scatter.Cell MeasureTheory
open Kpz.ThermalPressure.Ball
open scoped ComplexConjugate ENNReal

namespace Kpz.ThermalPressure

namespace Joint

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type*} {R : ι → H →L[ℂ] H} {E : Equilibrium H}
  {ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)}

omit [CompactSpace X] [T2Space X] in
/-- If the `m`-th power of a phase is the inverse cell translation, then on a small ball of
momenta the phase is close to one or its argument exceeds `π/m`. -/
lemma Model.root_gap (A : Model E R ρ) (j : ι) {m : ℕ} (hm : 0 < m) {x : X} {r : ℝ}
    (h : A.row j x ^ m = A.space (-1) x) (hx : ‖A.angle x‖ ≤ r) (hr : r < |A.rowArg j x|) :
    2/m ≤ ‖1 - A.row j x‖ := by
  obtain ⟨θ,hθ⟩ : ∃ θ, θ = A.rowArg j x := ⟨_,rfl⟩
  have hπ := Real.pi_pos
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hθπ : |θ| ≤ Real.pi := by rw [hθ]; exact Complex.abs_arg_le_pi _
  have hf (n : ℤ) : fourier n (θ : AddCircle (2*Real.pi)) = A.row j x ^ n := by
    rw [hθ]; exact A.fourier_rowArg j n x
  have hnorm (y : ℝ) (hy : |y| ≤ Real.pi) : ‖(y : AddCircle (2*Real.pi))‖ = |y| := by
    refine (AddCircle.norm_coe_eq_abs_iff (2*Real.pi) (by positivity)).mpr ?_
    rw [abs_of_pos (show 0 < 2*Real.pi by positivity)]
    linarith
  have hang : ((m*θ : ℝ) : AddCircle (2*Real.pi)) = -A.angle x := by
    have h₁ : fourier 1 (((m*θ : ℝ) : AddCircle (2*Real.pi)) + A.angle x) = 1 := by
      have h₂ : fourier 1 ((m*θ : ℝ) : AddCircle (2*Real.pi)) = A.row j x ^ m := by
        have h₃ := hf m
        rw [zpow_natCast] at h₃
        rw [← h₃,fourier_coe_apply,fourier_coe_apply]
        congr 1
        push_cast
        ring
      rw [fourier_one_add,h₂,h,A.fourier_angle,← ContinuousMap.mul_apply,← A.space_add,
        neg_add_cancel,A.space_zero]
      rfl
    have h₂ := chord_lower (((m*θ : ℝ) : AddCircle (2*Real.pi)) + A.angle x)
    rw [h₁,sub_self,norm_zero] at h₂
    have h₃ : ‖((m*θ : ℝ) : AddCircle (2*Real.pi)) + A.angle x‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      by_contra! h₄
      have : 0 < 2/Real.pi*‖((m*θ : ℝ) : AddCircle (2*Real.pi)) + A.angle x‖ := by positivity
      linarith
    exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp h₃)
  have hbig : Real.pi/m < |θ| := by
    by_contra! h₁
    have h₂ : |m*θ| ≤ Real.pi := by
      rw [abs_mul,abs_of_pos (by linarith : (0:ℝ) < m)]
      rw [le_div_iff₀ (by linarith)] at h₁
      linarith
    have h₃ := hnorm _ h₂
    rw [hang,norm_neg,abs_mul,abs_of_pos (by linarith : (0:ℝ) < m)] at h₃
    rw [← hθ] at hr
    nlinarith [abs_nonneg θ]
  have hc := chord_lower (θ : AddCircle (2*Real.pi))
  rw [hf 1,zpow_one,hnorm θ hθπ] at hc
  refine le_trans ?_ hc
  calc (2:ℝ)/m = 2/Real.pi*(Real.pi/m) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hbig.le (by positivity)

end Joint

lemma chordSup_ball {r : ℝ} (hr : 0 < r) : 0 ≤ Kernel.chordSup 0 (2*r) ∧
    Kernel.chordSup 0 (2*r) ≤ r := by
  have : Nonempty (Set.Icc (0 - 2*r/2) (0 + 2*r/2)) :=
    ⟨⟨0,by constructor <;> linarith⟩⟩
  constructor
  · exact Real.iSup_nonneg fun k => norm_nonneg _
  · refine ciSup_le fun k => ?_
    have h₁ := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(k:ℝ))
    rw [Complex.ofReal_neg,mul_neg,norm_sub_rev] at h₁
    refine h₁.trans ?_
    rw [Real.norm_eq_abs,abs_neg,abs_le]
    obtain ⟨h₂,h₃⟩ := k.2
    constructor <;> linarith

/-- The parameters of the interval theorems on a ball of radius `r`. -/
lemma ball_log {r : ℝ} (hr : 0 < r) (h : r ≤ 1/4) : 2 ≤ 1/(2*r) ∧ 1 ≤ 2*r*(1/(2*r))^1 ∧
    0 ≤ 1 + Real.log (1/(2*r)) ∧ 1 + Real.log (1/(2*r)) ≤ scaleLog r := by
  have h₁ : 2 ≤ 1/(2*r) := by rw [le_div_iff₀ (by positivity)]; linarith
  refine ⟨h₁,?_,?_,?_⟩
  · rw [pow_one]
    field_simp
    exact le_rfl
  · have := Real.log_nonneg (by linarith : 1 ≤ 1/(2*r))
    linarith
  · unfold scaleLog
    have := Real.log_le_log (by positivity) (one_div_le_one_div_of_le hr (by linarith : r ≤ 2*r))
    linarith

namespace Kernel
open Joint Joint.RowFamily HalfLine

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  {hS : IsDefiningSU S} {site : RowIndex d}
  {D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)} {m : ℕ} [NeZero m] {c κ : Flows} {hc : Periodic.width c + 1 ≤ m}
  {F : PhysicalFamily (square D hS (rank_bound site)) site}
  {g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1}
  {v : Fin n → ℝ} {T : Fusion.AtomTable}
  {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {ρ : C(Ω,ℂ) →⋆ₐ[ℂ] (g.form.H →L[ℂ] g.form.H)}

/-- The rows have increments of order `r³` on the balls of momenta, with one constant for all
spectral models. -/
theorem ball_bound (X : FamilyRows hS D F hc g v)
    (hv : v ≠ 0)
    (hR : DoubleRows.Separated (registers F) S v)
    (he : ‖cellCharge hS D hc g v‖ = 1) :
    ∃ C : ℝ, ∀ (A : Model g.equilibrium (X.family hv).operators ρ)
      (Dt : Transform ρ (cellCharge hS D hc g v)),
      BallBound (cyclicLaw ρ (cellCharge hS D hc g v)) (fun w => ‖A.angle w‖) (rowPhase A Dt) C := by
  obtain ⟨C,hC,h⟩ := ball_increment (ρ := ρ) X hv hR he
  exact ⟨C,fun A Dt => ⟨hC,(rowPhase_model A Dt).unit,(rowPhase_model A Dt).measurable,
    A.angle_measurable.norm,fun i u r hr h₁ => h A Dt i u hr h₁⟩⟩

/-- **The frequency of a flow on a ball of momenta.** -/
theorem ball_time (hF : Canonical hS D F)
    (hT : F.spectrum T) (hκ : Periodic.width κ + 1 ≤ m)
    (ϑ : TimeWeight F T hc κ)
    (X : FamilyRows hS D F hc g v) (hv : v ≠ 0)
    (hR : DoubleRows.Separated (registers F) S v)
    (he : ‖cellCharge hS D hc g v‖ = 1)
    (C : Cutoff) :
    ∃ K : ℝ, 0 < K ∧ ∀ (A : Model g.equilibrium (X.family hv).operators ρ)
      (Dt : Transform ρ (cellCharge hS D hc g v)) {M r : ℝ}, 2 ≤ M → Fusion.width site ≤ M →
      0 < r → r ≤ 1/4 → M ≤ 1/(2*r) → ∀ ω : Ω → ℝ,
      IsFrequency hS D Dt κ ω →
      IntegrableOn (fun w => |ω w - RowSum.band (rowPhase A Dt)
          (Rows.tiltWeight F T hc)
          ϑ.W 1 C M w|)
        {w | ‖A.angle w‖ ≤ r} (cyclicLaw ρ (cellCharge hS D hc g v)) ∧
      (∫ w in {w | ‖A.angle w‖ ≤ r}, |ω w - RowSum.band (rowPhase A Dt)
          (Rows.tiltWeight F T hc)
          ϑ.W 1 C M w|
          ∂cyclicLaw ρ (cellCharge hS D hc g v)) ≤ K*M*r^3*scaleLog r^14 := by
  obtain ⟨C₀,h⟩ := interval_resolution_time (ρ := ρ) hF hT hκ ϑ X hv hR he C 1 2
  obtain ⟨J,hJ⟩ : ∃ J : ℝ, J = ‖(ϑ.J : ℂ)‖ := ⟨_,rfl⟩
  have hJ₀ : 0 ≤ J := hJ ▸ norm_nonneg _
  refine ⟨2*(max C₀ 1)*(J+5),by positivity,?_⟩
  intro A Dt M r hM hwidth hr hr' hMr ω hω
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ball_log hr hr'
  obtain ⟨hi,hb⟩ := h A Dt (N := 1/(2*r)) (k₀ := 0) (ℓ := 2*r) h₁ h₂ (by linarith) hM hwidth hMr ω hω
  have hset : A.interval 0 (2*r) = {w | ‖A.angle w‖ ≤ r} := by
    ext w
    simp only [Model.interval,Set.mem_setOf_eq,AddCircle.coe_zero,sub_zero]
    rw [mul_div_cancel_left₀ r two_ne_zero]
  rw [hset] at hi hb
  refine ⟨hi.abs,?_⟩
  rw [div_le_iff₀ (by positivity),← hJ] at hb
  refine hb.trans ?_
  obtain ⟨hs₀,hs⟩ := chordSup_ball hr
  have hL := scaleLog_one hr (by linarith)
  have h₅ : chordSup 0 (2*r)^2*(1+J*M)*(1+Real.log (1/(2*r)))^14 + 1/(1/(2*r))^2 ≤
      (J+5)*M*r^2*scaleLog r^14 := by
    have h₆ : 1/(1/(2*r))^2 = 4*r^2 := by field_simp; norm_num
    have h₇ : (1:ℝ) ≤ scaleLog r^14 := one_le_pow₀ hL
    rw [h₆]
    calc _ ≤ r^2*(1+J*M)*scaleLog r^14 + 4*r^2*scaleLog r^14 := by
          refine add_le_add (mul_le_mul ?_ (pow_le_pow_left₀ h₃ h₄ 14) (by positivity)
            (by positivity)) (le_mul_of_one_le_right (by positivity) h₇)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs₀ hs 2) (by positivity)
      _ = (J*M+5)*(r^2*scaleLog r^14) := by ring
      _ ≤ ((J+5)*M)*(r^2*scaleLog r^14) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith
      _ = _ := by ring
  have h₈ : 0 ≤ chordSup 0 (2*r)^2*(1+J*M)*(1+Real.log (1/(2*r)))^14 + 1/(1/(2*r))^2 := by
    positivity
  calc _ ≤ max C₀ 1*((J+5)*M*r^2*scaleLog r^14)*(2*r) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact (mul_le_mul_of_nonneg_right (le_max_left C₀ 1) h₈).trans
          (mul_le_mul_of_nonneg_left h₅ (by positivity))
    _ = _ := by ring

/-- **The site momentum on a ball of momenta.** -/
theorem ball_static (hF : Canonical hS D F)
    (hT : F.spectrum T)
    (X : FamilyRows hS D F hc g v) (hv : v ≠ 0)
    (h₁ : Periodic.width unitFlow + 1 ≤ m)
    (hR : DoubleRows.Separated (registers F) S v)
    (he : ‖cellCharge hS D hc g v‖ = 1) (C : Cutoff) :
    ∃ K : ℝ, 0 < K ∧ ∀ (A : Model g.equilibrium (X.family hv).operators ρ)
      (Dt : Transform ρ (cellCharge hS D hc g v)) {M r : ℝ}, 2 ≤ M → Fusion.width site ≤ M →
      0 < r → r ≤ 1/4 → 2*m*r ≤ 1 → M ≤ 1/(2*r) → ∀ k : Ω → ℝ,
      (∀ w, k w = -A.rowArg (site,0) w) →
      IntegrableOn (fun w => |k w + RowSum.band (rowPhase A Dt)
          (Rows.tiltWeight F T hc)
          (flowWeight F T hc h₁) 0 C M w|)
        {w | ‖A.angle w‖ ≤ r} (cyclicLaw ρ (cellCharge hS D hc g v)) ∧
      (∫ w in {w | ‖A.angle w‖ ≤ r}, |k w + RowSum.band (rowPhase A Dt)
          (Rows.tiltWeight F T hc)
          (flowWeight F T hc h₁) 0 C M w|
          ∂cyclicLaw ρ (cellCharge hS D hc g v)) ≤ K*M^2*r^3*scaleLog r^14 := by
  let : IsProbabilityMeasure (cyclicLaw ρ (cellCharge hS D hc g v)) := cyclicLaw_probability _ _ he
  obtain ⟨C₀,h⟩ := static_interval_momentum (ρ := ρ) hF hT X hv h₁ hR he C 1 2
  obtain ⟨C₁,hball⟩ := ball_bound (ρ := ρ) X hv hR he
  obtain ⟨E,hE⟩ : ∃ E : ℝ, E = C₁*Fusion.width site^4 := ⟨_,rfl⟩
  obtain ⟨E₀,hE₀,henv⟩ := (flow_chart (hc := hc)
    hF hT h₁).2.envelope C
  obtain ⟨J,hJ⟩ : ∃ J : ℝ, J = ‖((flowFactor site D
    hS hc h₁ : ℝ) : ℂ)‖ := ⟨_,rfl⟩
  have hJ₀ : 0 ≤ J := hJ ▸ norm_nonneg _
  obtain ⟨V,hV⟩ : ∃ V : ℝ, V = Real.pi + 3*d*Real.pi*E₀ := ⟨_,rfl⟩
  have hV₀ : 0 < V := by rw [hV]; positivity
  have hm₀ : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast hm₀
  refine ⟨2*(max C₀ 1)*(J+5) + V*m^2*(|E|+1),by positivity,?_⟩
  intro A Dt M r hM hwidth hr hr' hmr hMr k hk
  obtain ⟨h₂,h₃,h₄,h₅⟩ := ball_log hr hr'
  have hL := scaleLog_one hr (by linarith)
  have hM₀ : 0 < M := by linarith
  have hB := hball A Dt
  have hE' : 0 ≤ E := by rw [hE]; have := hB.pos; positivity
  obtain ⟨hi,hb⟩ := h A Dt (N := 1/(2*r)) (k₀ := 0) (ℓ := 2*r) h₂ h₃ (by linarith)
    (by rw [abs_zero]; linarith [Real.pi_gt_three]) hM hwidth hMr k hk
  obtain ⟨β,hβ⟩ : ∃ β, β = RowSum.band (rowPhase A Dt)
      (Rows.tiltWeight F T hc)
      (flowWeight F T hc h₁) 0 C M := ⟨_,rfl⟩
  change IntegrableOn (fun w => k w + RowSum.band (rowPhase A Dt) _ _ 0 C M w) _ _ at hi
  change (∫ w in _, |k w + RowSum.band (rowPhase A Dt) _ _ 0 C M w| ∂_)/(2*r) ≤ _ at hb
  rw [← hβ] at hi hb ⊢
  rw [div_le_iff₀ (by positivity),← hJ] at hb
  have hβm : Measurable β := by
    rw [hβ]
    exact Cut.measurable_weighted _ (henv M hM).1.measurable
      (RowSum.phase_measurable hB.measurable)
  have hkm : Measurable k := by
    have : k = fun w => -A.rowArg (site,0) w := funext hk
    rw [this]; exact (A.rowArg_measurable _).neg
  have hsup (w) : |k w + β w| ≤ V := by
    have h₆ : |k w| ≤ Real.pi := by
      rw [hk,abs_neg]; exact Complex.abs_arg_le_pi _
    have h₇ : |β w| ≤ 3*d*Real.pi*E₀ := by
      rw [hβ]
      refine ((henv M hM).1.supremum hM hE₀.le (RowSum.angle_unit hB.unit) w).trans ?_
      exact div_le_self (by positivity) (one_le_pow₀ (by linarith))
    rw [hV]
    exact (abs_add_le _ _).trans (add_le_add h₆ h₇)
  have hfm : Measurable fun w => |k w + β w| := (hkm.add hβm).abs
  have hfi : Integrable (fun w => |k w + β w|) (cyclicLaw ρ (cellCharge hS D hc g v)) :=
    (integrable_const V).mono' hfm.aestronglyMeasurable (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs,abs_abs]; exact hsup w)
  refine ⟨hfi.integrableOn,?_⟩
  obtain ⟨P,hP⟩ : ∃ P : Set Ω, P = {w | |k w - 0| ≤ 2*r/2} := ⟨_,rfl⟩
  obtain ⟨Q,hQ⟩ : ∃ Q : Set Ω, Q = {w | ‖A.angle w‖ ≤ r} ∩ {w | r < |k w|} := ⟨_,rfl⟩
  have hPm : MeasurableSet P := by
    rw [hP]; exact measurableSet_le (hkm.sub_const _).abs measurable_const
  have hQm : MeasurableSet Q := by
    rw [hQ]
    exact (measurableSet_le A.angle_measurable.norm measurable_const).inter
      (measurableSet_lt measurable_const hkm.abs)
  have hcover : {w | ‖A.angle w‖ ≤ r} ⊆ P ∪ Q := by
    intro w hw
    by_cases h₆ : |k w| ≤ r
    · left
      rw [hP,Set.mem_setOf_eq,sub_zero,mul_div_cancel_left₀ r two_ne_zero]
      exact h₆
    · right
      rw [hQ]
      exact ⟨hw,not_le.mp h₆⟩
  rw [← hP] at hb
  have hmass : (cyclicLaw ρ (cellCharge hS D hc g v)).real Q ≤ m^2*(E*r^3*scaleLog r^10) := by
    obtain ⟨f,hf⟩ : ∃ f : Ω → ℝ, f = fun w =>
      ‖1 - rowPhase A Dt site w ((0:ℝ):ℂ)‖^2 := ⟨_,rfl⟩
    have hfin (s : Set Ω) : IntegrableOn f s (cyclicLaw ρ (cellCharge hS D hc g v)) := by
      rw [hf]; exact hB.increment_integrable _ _ s
    have h₆ : (4/(m:ℝ)^2)*(cyclicLaw ρ (cellCharge hS D hc g v)).real Q ≤
        ∫ w in Q, f w ∂cyclicLaw ρ (cellCharge hS D hc g v) := by
      have h₇ : (∫ _ in Q, (4/(m:ℝ)^2) ∂cyclicLaw ρ (cellCharge hS D hc g v)) =
          (4/(m:ℝ)^2)*(cyclicLaw ρ (cellCharge hS D hc g v)).real Q := by
        rw [setIntegral_const,smul_eq_mul,mul_comm]
      rw [← h₇]
      refine setIntegral_mono_on_ae (integrable_const _).integrableOn (hfin Q) hQm ?_
      filter_upwards [site_momentum hS D X hv A Dt,
        (extend A Dt site).real 0] with w h₇ h₈ hw
      rw [hQ] at hw
      have h₉ : r < |A.rowArg (site,0) w| := by
        have := hw.2
        rw [Set.mem_setOf_eq,hk,abs_neg] at this
        exact this
      rw [Complex.ofReal_zero] at h₈
      rw [h₈] at h₇
      have h₁₀ := A.root_gap _ hm₀ h₇ hw.1 h₉
      rw [hf]
      change 4/(m:ℝ)^2 ≤ ‖1 - (extend A Dt site).F w ((0:ℝ):ℂ)‖^2
      rw [Complex.ofReal_zero,h₈]
      calc 4/(m:ℝ)^2 = (2/(m:ℝ))^2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) h₁₀ 2
    have h₇ : (∫ w in Q, f w ∂cyclicLaw ρ (cellCharge hS D hc g v)) ≤ E*r^3*scaleLog r^10 := by
      refine (setIntegral_mono_set (hfin {w | ‖A.angle w‖ ≤ r}) (ae_of_all _ fun w => by
        rw [hf]; exact sq_nonneg _) (Eventually.of_forall (fun w hw => by
          rw [hQ] at hw; exact hw.1))).trans ?_
      rw [hf]
      refine (hB.increment site 0 hr (by linarith)).trans (le_of_eq ?_)
      rw [hE,abs_zero]; ring
    have h₈ := h₆.trans h₇
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h₈
    have h₉ : 0 ≤ E*r^3*scaleLog r^10 := by positivity
    nlinarith [mul_nonneg h₉ (sq_nonneg (m:ℝ)),measureReal_nonneg (μ := cyclicLaw ρ
      (cellCharge hS D hc g v)) (s := Q)]
  obtain ⟨hs₀,hs⟩ := chordSup_ball hr
  have hL₁₄ : (1:ℝ) ≤ scaleLog r^14 := one_le_pow₀ hL
  have h₆ : chordSup 0 (2*r)^2*(M*(1+J*M))*(1+Real.log (1/(2*r)))^14 + 1/(1/(2*r))^2 ≤
      (J+5)*M^2*r^2*scaleLog r^14 := by
    have h₇ : 1/(1/(2*r))^2 = 4*r^2 := by field_simp; norm_num
    rw [h₇]
    calc _ ≤ r^2*(M*(1+J*M))*scaleLog r^14 + 4*r^2*scaleLog r^14 := by
          refine add_le_add (mul_le_mul ?_ (pow_le_pow_left₀ h₄ h₅ 14) (by positivity)
            (by positivity)) (le_mul_of_one_le_right (by positivity) hL₁₄)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs₀ hs 2) (by positivity)
      _ = (M*(1+J*M)+4)*(r^2*scaleLog r^14) := by ring
      _ ≤ ((J+5)*M^2)*(r^2*scaleLog r^14) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith
      _ = _ := by ring
  have h₇ : 0 ≤ chordSup 0 (2*r)^2*(M*(1+J*M))*(1+Real.log (1/(2*r)))^14 + 1/(1/(2*r))^2 := by
    positivity
  have h₈ : (∫ w in P, |k w + β w| ∂cyclicLaw ρ (cellCharge hS D hc g v)) ≤
      2*(max C₀ 1)*(J+5)*M^2*r^3*scaleLog r^14 := by
    refine hb.trans ?_
    calc _ ≤ max C₀ 1*((J+5)*M^2*r^2*scaleLog r^14)*(2*r) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact (mul_le_mul_of_nonneg_right (le_max_left C₀ 1) h₇).trans
            (mul_le_mul_of_nonneg_left h₆ (by positivity))
      _ = _ := by ring
  have h₉ : (∫ w in Q, |k w + β w| ∂cyclicLaw ρ (cellCharge hS D hc g v)) ≤
      V*m^2*(|E|+1)*M^2*r^3*scaleLog r^14 := by
    have h₁₀ : (∫ w in Q, |k w + β w| ∂cyclicLaw ρ (cellCharge hS D hc g v)) ≤
        V*(cyclicLaw ρ (cellCharge hS D hc g v)).real Q := by
      refine (integral_mono_of_nonneg (ae_of_all _ fun w => abs_nonneg _)
        (integrable_const V) (ae_of_all _ hsup)).trans (le_of_eq ?_)
      rw [setIntegral_const,smul_eq_mul,mul_comm]
    refine h₁₀.trans ((mul_le_mul_of_nonneg_left hmass hV₀.le).trans ?_)
    have h₁₁ : scaleLog r^10 ≤ scaleLog r^14 := pow_le_pow_right₀ hL (by norm_num)
    have h₁₂ : E ≤ |E|+1 := (le_abs_self _).trans (by linarith)
    have h₁₃ : (1:ℝ) ≤ M^2 := one_le_pow₀ (by linarith)
    calc _ = V*m^2*E*1*r^3*scaleLog r^10 := by ring
      _ ≤ _ := by gcongr
  have hPQ : IntegrableOn (fun w => |k w + β w|) (P ∪ Q)
      (cyclicLaw ρ (cellCharge hS D hc g v)) := hfi.integrableOn
  calc _ ≤ ∫ w in P ∪ Q, |k w + β w| ∂cyclicLaw ρ (cellCharge hS D hc g v) :=
        setIntegral_mono_set hPQ (ae_of_all _ fun w => abs_nonneg _)
          (Eventually.of_forall hcover)
    _ ≤ (∫ w in P, |k w + β w| ∂cyclicLaw ρ (cellCharge hS D hc g v)) +
        ∫ w in Q, |k w + β w| ∂cyclicLaw ρ (cellCharge hS D hc g v) := by
        rw [← integral_add_measure hfi.integrableOn hfi.integrableOn]
        exact integral_mono_measure (Measure.restrict_union_le P Q)
          (ae_of_all _ fun w => abs_nonneg _)
          (Integrable.add_measure (hfi.integrableOn (s := P)) (hfi.integrableOn (s := Q)))
    _ ≤ _ := by linarith

end Kernel
end Kpz.ThermalPressure
