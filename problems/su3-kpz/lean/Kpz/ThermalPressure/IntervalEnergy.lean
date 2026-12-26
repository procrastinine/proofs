import Kpz.ThermalPressure.KernelBallPhase
import Kpz.ThermalPressure.MomentumLaw
import Kpz.ThermalPressure.BandTime

/-!
# The change of a charge on an interval of momenta

On an interval of momenta the band approximation has a small second moment,
and it agrees with the time frequency up to a small mean error. If `t` is the
time and `J` the time factor, a cutoff scale `M` with `t ≤ M⁴` and
`|J| t ≤ M³` balances both contributions. The mean of `1 - cos tω` over the
interval is then `D² M⁴` times the length, up to logarithms, where `D` is the
largest value of `|1 - e^{-ik}|` on the interval.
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

namespace Kpz.ThermalPressure

/-- The error of replacing a phase by an approximation enters linearly, the approximation
quadratically. -/
lemma one_sub_cos_split (x y : ℝ) : 1 - Real.cos x ≤ y^2 + 2*|x-y| := by
  have h₁ : 1 - Real.cos x = 2*Real.sin (x/2)^2 := by
    have := Real.cos_two_mul' (x/2)
    rw [show 2*(x/2) = x by ring] at this
    have h := Real.sin_sq_add_cos_sq (x/2)
    linarith
  have h₂ : Real.sin (x/2) = Real.sin (y/2)*Real.cos ((x-y)/2) +
      Real.cos (y/2)*Real.sin ((x-y)/2) := by
    rw [← Real.sin_add]; congr 1; ring
  have h₃ : |Real.sin (x/2)| ≤ |y|/2 + |Real.sin ((x-y)/2)| := by
    rw [h₂]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans ?_
      refine Real.abs_sin_le_abs.trans (le_of_eq ?_)
      rw [abs_div,abs_two]
    · rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
  have h₄ : |Real.sin ((x-y)/2)| ≤ |x-y|/2 := by
    refine Real.abs_sin_le_abs.trans (le_of_eq ?_)
    rw [abs_div,abs_two]
  have h₅ := Real.abs_sin_le_one ((x-y)/2)
  have h₆ := abs_nonneg (Real.sin ((x-y)/2))
  have h₇ : Real.sin (x/2)^2 ≤ (|y|/2 + |Real.sin ((x-y)/2)|)^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h₃ 2
  have h₈ := sq_abs y
  rw [h₁]
  nlinarith [sq_nonneg (|y|/2 - |Real.sin ((x-y)/2)|)]

/-- The mean of `1 - cos tω` over a set, from the second moment of an approximation `B` of `ω` and
the mean of its error. The scale satisfies `t ≤ M⁴` and `Jt ≤ M³`. -/
lemma energy_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {s : Set Ω} {ω B : Ω → ℝ}
    {z : Ω → ℂ} {t J M N ℓ P Q K₁ K₂ : ℝ} {a L : ℕ} (hz : ∀ w, ‖z w‖ ≤ 1)
    (hω : ∀ᵐ x ∂μ, Complex.exp ((t:ℂ)*ω x*Complex.I) = z x)
    (h₃ : IntegrableOn (fun w => B w^2) s μ) (h₅ : IntegrableOn (fun w => ω w - B w) s μ)
    (hK₁ : 0 ≤ K₁) (hJ₀ : 0 ≤ J) (hP₀ : 0 ≤ P) (hQ₀ : 0 ≤ Q) (hℓ : 0 < ℓ) (hM : 4 ≤ M) (hMN : M ≤ N)
    (ht : 0 ≤ t) (htM : t ≤ M^4) (hJt : J*t ≤ M^3) (hQP : Q ≤ (3*Real.pi/2)^2*P)
    (h₄ : ∫ w in s, B w^2 ∂μ ≤ K₁*(J/M+1/M^2)^2*((ℓ*Q)*(1+Real.log (N^a))^10))
    (h₆ : ∫ w in s, |ω w - B w| ∂μ ≤ K₂*(P*(1+J*M)*(1+Real.log N)^14 + 1/N^(L+4))*ℓ) :
    ∫ w in s, (1 - (z w).re) ∂μ ≤
      (K₁*4*(3*Real.pi/2)^2*(a+1)^10 + 4*max K₂ 0+1)*ℓ*(P*M^4*(1+Real.log N)^14 + 1/N^L) := by
  have hM₀ : 0 < M := by linarith
  have hN₀ : 0 < N := by linarith
  have hrl : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hlog : (1+Real.log (N^a))^10 ≤ (a+1)^10*(1+Real.log N)^14 := by
    rw [Real.log_pow]
    calc (1+a*Real.log N)^10 ≤ ((a+1)*(1+Real.log N))^10 := by
          refine pow_le_pow_left₀ (by positivity) ?_ 10
          nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) hrl]
      _ = (a+1)^10*(1+Real.log N)^10 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith) (by norm_num)) (by positivity)
  have hlog₀ : 0 ≤ (1+Real.log (N^a))^10 := by
    rw [Real.log_pow]; positivity
  obtain ⟨R,hR'⟩ : ∃ R, R = 1+Real.log N := ⟨_,rfl⟩
  have hR₁ : 1 ≤ R := by rw [hR']; linarith
  rw [← hR'] at h₆ hlog ⊢
  obtain ⟨R₀,hR₀⟩ : ∃ R₀, R₀ = (1+Real.log (N^a))^10 := ⟨_,rfl⟩
  rw [← hR₀] at h₄ hlog hlog₀
  have hsq : t*(J/M+1/M^2) ≤ 2*M^2 := by
    have h₇ : t*(J/M+1/M^2) = (J*t)/M + t/M^2 := by ring
    have h₈ : J*t/M ≤ M^2 := by rw [div_le_iff₀ hM₀]; linarith [show M^2*M = M^3 by ring]
    have h₉ : t/M^2 ≤ M^2 := by
      rw [div_le_iff₀ (by positivity)]; linarith [show M^2*M^2 = M^4 by ring]
    rw [h₇]; linarith
  have hsecond : t^2*(∫ w in s, B w^2 ∂μ) ≤
      K₁*4*(3*Real.pi/2)^2*(a+1)^10*ℓ*(P*M^4*R^14) := by
    refine (mul_le_mul_of_nonneg_left h₄ (sq_nonneg t)).trans ?_
    have h₇ : (t*(J/M+1/M^2))^2 ≤ (2*M^2)^2 := pow_le_pow_left₀ (by positivity) hsq 2
    have h₈ : Q*R₀ ≤ ((3*Real.pi/2)^2*P)*((a+1)^10*R^14) :=
      mul_le_mul hQP hlog hlog₀ (by positivity)
    calc _ = (K₁*ℓ)*((t*(J/M+1/M^2))^2*(Q*R₀)) := by ring
      _ ≤ (K₁*ℓ)*((2*M^2)^2*(((3*Real.pi/2)^2*P)*((a+1)^10*R^14))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h₇ h₈ (mul_nonneg hQ₀ hlog₀) (by positivity))
          (by positivity)
      _ = _ := by ring
  have hfirst : 2*t*(∫ w in s, |ω w - B w| ∂μ) ≤ 4*max K₂ 0*ℓ*(P*M^4*R^14 + 1/N^L) := by
    refine (mul_le_mul_of_nonneg_left h₆ (by positivity)).trans ?_
    have h₇ : t*(1+J*M) ≤ 2*M^4 := by
      have : J*t*M ≤ M^3*M := mul_le_mul_of_nonneg_right hJt hM₀.le
      nlinarith
    have h₈ : t*(1/N^(L+4)) ≤ 1/N^L := by
      rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,pow_add,mul_comm]
      exact mul_le_mul_of_nonneg_left (htM.trans (pow_le_pow_left₀ hM₀.le hMN 4)) (by positivity)
    have h₉ : 0 ≤ P*(1+J*M)*R^14 + 1/N^(L+4) := by positivity
    have h₁₀ : 0 ≤ 1/N^L := by positivity
    have h₁₁ : t*(P*(1+J*M)*R^14 + 1/N^(L+4)) ≤ 2*(P*M^4*R^14 + 1/N^L) := by
      have h₁₂ : (P*R^14)*(t*(1+J*M)) ≤ (P*R^14)*(2*M^4) :=
        mul_le_mul_of_nonneg_left h₇ (by positivity)
      linarith [show t*(P*(1+J*M)*R^14 + 1/N^(L+4)) = (P*R^14)*(t*(1+J*M)) + t*(1/N^(L+4)) by ring]
    calc _ = 2*ℓ*(t*(P*(1+J*M)*R^14 + 1/N^(L+4)))*K₂ := by ring
      _ ≤ 2*ℓ*(t*(P*(1+J*M)*R^14 + 1/N^(L+4)))*max K₂ 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      _ = 2*ℓ*max K₂ 0*(t*(P*(1+J*M)*R^14 + 1/N^(L+4))) := by ring
      _ ≤ 2*ℓ*max K₂ 0*(2*(P*M^4*R^14 + 1/N^L)) :=
        mul_le_mul_of_nonneg_left h₁₁ (by positivity)
      _ = _ := by ring
  have hdom : ∀ᵐ w ∂μ.restrict s, 1 - (z w).re ≤ t^2*B w^2 + 2*t*|ω w - B w| := by
    refine ae_restrict_of_ae ?_
    filter_upwards [hω] with w hw
    rw [← hw,show (t:ℂ)*ω w*Complex.I = ((t*ω w : ℝ):ℂ)*Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
    have h₇ := one_sub_cos_split (t*ω w) (t*B w)
    rw [← mul_sub,abs_mul,abs_of_nonneg ht,mul_pow] at h₇
    linarith
  have hsum := integral_mono_of_nonneg (ae_of_all _ fun w => by
      have := (Complex.re_le_norm _).trans (hz w)
      change 0 ≤ 1 - (z w).re
      linarith) ((h₃.const_mul (t^2)).add (h₅.abs.const_mul (2*t))) hdom
  refine hsum.trans ?_
  have hadd := integral_add (h₃.const_mul (t^2)) (h₅.abs.const_mul (2*t))
  simp only [integral_const_mul] at hadd
  refine hadd.le.trans ((add_le_add hsecond hfirst).trans ?_)
  have hX : 0 ≤ P*M^4*R^14 := by positivity
  have hZ : 0 ≤ 1/N^L := by positivity
  obtain ⟨U,hU⟩ : ∃ U, U = K₁*4*(3*Real.pi/2)^2*(a+1)^10 := ⟨_,rfl⟩
  have hU₀ : 0 ≤ U := by rw [hU]; positivity
  have hV₀ : 0 ≤ max K₂ 0 := le_max_right _ _
  rw [← hU]
  have hUZ : 0 ≤ U*ℓ*(1/N^L) := by positivity
  have hW : 0 ≤ ℓ*(P*M^4*R^14 + 1/N^L) := by positivity
  linarith [show (U+4*max K₂ 0+1)*ℓ*(P*M^4*R^14 + 1/N^L) = U*ℓ*(P*M^4*R^14) + U*ℓ*(1/N^L) +
    4*max K₂ 0*ℓ*(P*M^4*R^14 + 1/N^L) + ℓ*(P*M^4*R^14 + 1/N^L) by ring]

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

/-- The second moment of the band approximation of the time frequency on an interval. -/
lemma interval_band (ϑ : TimeWeight F T hc κ)
    (X : FamilyRows hS D F hc g v) (hv : v ≠ 0)
    (hR : DoubleRows.Separated (registers F) S v)
    (he : ‖cellCharge hS D hc g v‖ = 1) (C : Cutoff) :
    ∃ K : ℝ, 0 < K ∧ ∀ (A : Model g.equilibrium (X.family hv).operators ρ)
      (Dt : Transform ρ (cellCharge hS D hc g v)) {k₀ ℓ N M : ℝ},
      0 < ℓ → ℓ ≤ 1 → 1 ≤ ℓ*N → 4 ≤ M →
      IntegrableOn (fun w => RowSum.band (rowPhase A Dt)
          (Rows.tiltWeight F T hc)
          ϑ.W 1 C M w^2)
        (A.interval k₀ ℓ) (cyclicLaw ρ (cellCharge hS D hc g v)) ∧
      (∫ w in A.interval k₀ ℓ, RowSum.band (rowPhase A Dt)
          (Rows.tiltWeight F T hc)
          ϑ.W 1 C M w^2
          ∂cyclicLaw ρ (cellCharge hS D hc g v)) ≤
        K*(‖(ϑ.J : ℂ)‖/M+1/M^2)^2*
          ((ℓ*(‖(k₀ : AddCircle (2*Real.pi))‖+ℓ)^2)*(1+Real.log N)^10) := by
  obtain ⟨C₁,hC₁,h₁⟩ := interval_increment (ρ := ρ) X hv hR he
  obtain ⟨E₀,hE₀',h₂⟩ := WeightLaw.time_size ϑ.law C (NeZero.one_le : 1 ≤ d)
  refine ⟨(27*(d+1)*Real.pi*E₀)^2*C₁,by positivity,?_⟩
  intro A Dt k₀ ℓ N M hℓ hℓ₁ hN hM
  have hN₁ : 1 ≤ N := by
    have h : 0 < N := pos_of_mul_pos_right (one_pos.trans_le hN) hℓ.le
    nlinarith
  have hrl : 0 ≤ Real.log N := Real.log_nonneg hN₁
  obtain ⟨E,hE⟩ : ∃ E, E = C₁*(ℓ*(‖(k₀ : AddCircle (2*Real.pi))‖+ℓ)^2)*(1+Real.log N)^10 :=
    ⟨_,rfl⟩
  have hE₀ : 0 ≤ E := by rw [hE]; positivity
  have hG := rowPhase_model A Dt
  have hfin : IsFiniteMeasure (cyclicLaw ρ (cellCharge hS D hc g v)) := by
    unfold cyclicLaw; infer_instance
  obtain ⟨-,h₃,h₄⟩ := h₂ M hM
    (μ := (cyclicLaw ρ (cellCharge hS D hc g v)).restrict (A.interval k₀ ℓ))
    (g := RowSum.angle (rowPhase A Dt)) (E := √E) (RowSum.phase_measurable hG.measurable)
    (RowSum.angle_unit hG.unit) (ae_of_all _ fun x => by
      rw [Real.sq_sqrt hE₀,hE]
      refine le_trans ?_ (h₁ A Dt x.1 x.2 hℓ hℓ₁ hN)
      have hme : Measurable fun w => rowPhase A Dt x.1 w x.2 :=
        hG.measurable.comp (measurable_id.prodMk (measurable_const (a := (x.1,x.2))))
      refine integral_mono_of_nonneg (ae_of_all _ fun w => sq_nonneg _)
        ((integrable_const (4:ℝ)).mono' ((measurable_const.sub hme).norm.pow_const
          2).aestronglyMeasurable (ae_of_all _ fun w => ?_)) (ae_of_all _ fun w => ?_)
      · have h₅ := norm_sub_le (1:ℂ) (rowPhase A Dt x.1 w x.2)
        rw [norm_one,hG.unit] at h₅
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [norm_nonneg (1 - rowPhase A Dt x.1 w x.2)]
      · dsimp only
        rw [← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        have h₅ : RowSum.angle (rowPhase A Dt) w x = -(1 - rowPhase A Dt x.1 w x.2).im := by
          rw [Complex.sub_im,Complex.one_im]; unfold RowSum.angle; ring
        rw [h₅,abs_neg]
        exact Complex.abs_im_le_norm _)
  refine ⟨h₃,h₄.trans (le_of_eq ?_)⟩
  rw [show 27*((d:ℝ)+1)*Real.pi*E₀*√E*(‖(ϑ.J : ℂ)‖/M+1/M^2) =
    (27*((d:ℝ)+1)*Real.pi*E₀*(‖(ϑ.J : ℂ)‖/M+1/M^2))*√E by ring,mul_pow,Real.sq_sqrt hE₀,hE]
  ring

/-- **The change of the charge on an interval of momenta** under the flow with the frequency `ω`
during the time `t`. The scale `M` is chosen so that `t ≤ M⁴` and `|J|t ≤ M³`. -/
theorem interval_energy (hF : Canonical hS D F)
    (hT : F.spectrum T) (hκ : Periodic.width κ + 1 ≤ m)
    (ϑ : TimeWeight F T hc κ)
    (X : FamilyRows hS D F hc g v) (hv : v ≠ 0)
    (hR : DoubleRows.Separated (registers F) S v)
    (he : ‖cellCharge hS D hc g v‖ = 1) (a L : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (A : Model g.equilibrium (X.family hv).operators ρ)
      (Dt : Transform ρ (cellCharge hS D hc g v)),
      ∀ {N k₀ ℓ M t : ℝ}, 1 ≤ ℓ*N^a → ℓ ≤ 1 → 4 ≤ M →
      Fusion.width site ≤ M → M ≤ N → 0 ≤ t → t ≤ M^4 →
      ‖(ϑ.J : ℂ)‖*t ≤ M^3 →
      ∀ ω : Ω → ℝ, IsFrequency hS D Dt κ ω → ∀ z : Ω → ℂ, (∀ w, ‖z w‖ ≤ 1) →
      (∀ᵐ w ∂cyclicLaw ρ (cellCharge hS D hc g v), Complex.exp ((t:ℂ) * ω w * Complex.I) = z w) →
      (∫ w in A.interval k₀ ℓ, (1 - (z w).re) ∂cyclicLaw ρ (cellCharge hS D hc g v)) ≤
        K*ℓ*(chordSup k₀ ℓ^2*M^4*(1+Real.log N)^14 + 1/N^L) := by
  obtain ⟨C⟩ : Nonempty Cutoff := ⟨smoothCutoff⟩
  obtain ⟨K₁,hK₁,h₁⟩ := interval_band (ρ := ρ) ϑ X hv hR he C
  obtain ⟨K₂,h₂⟩ := interval_resolution_time (ρ := ρ) hF hT hκ ϑ X hv hR he C a (L+4)
  obtain ⟨J,hJ⟩ : ∃ J, J = ‖(ϑ.J : ℂ)‖ := ⟨_,rfl⟩
  have hJ₀ : 0 ≤ J := by rw [hJ]; exact norm_nonneg _
  refine ⟨K₁*4*(3*Real.pi/2)^2*(a+1)^10 + 4*max K₂ 0+1,by positivity,?_⟩
  intro A Dt N k₀ ℓ M t hℓN hℓ₁ hM hwidth hMN ht htM hJt ω hω z hz hωz
  rw [← hJ] at hJt
  have hfin : IsProbabilityMeasure (cyclicLaw ρ (cellCharge hS D hc g v)) :=
    cyclicLaw_probability _ _ he
  have hN : 4 ≤ N := hM.trans hMN
  have hℓ : 0 < ℓ := by
    by_contra h
    have : ℓ*N^a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) (by positivity)
    linarith
  obtain ⟨h₃,h₄⟩ := h₁ A Dt (k₀ := k₀) hℓ hℓ₁ hℓN hM
  obtain ⟨h₅,h₆⟩ := h₂ A Dt (k₀ := k₀) (by linarith : 2 ≤ N) hℓN hℓ₁ (by linarith : 2 ≤ M) hwidth hMN ω hω
  rw [div_le_iff₀ hℓ] at h₆
  have hσ : (‖(k₀ : AddCircle (2*Real.pi))‖+ℓ)^2 ≤ (3*Real.pi/2)^2*chordSup k₀ ℓ^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (chordSup_ge k₀ hℓ hℓ₁) 2
  exact energy_bound hz hωz h₃ h₅ hK₁.le hJ₀ (sq_nonneg _)
    (sq_nonneg _) hℓ hM hMN ht htM hJt hσ (by rw [hJ]; exact h₄) (by rw [hJ]; exact h₆)

end Kernel
end Kpz.ThermalPressure
