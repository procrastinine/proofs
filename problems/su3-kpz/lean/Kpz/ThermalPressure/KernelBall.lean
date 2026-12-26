import Kpz.ThermalPressure.CutFamily
import Kpz.ThermalPressure.OriginLaw

/-!
# Increments of the rows on small balls of momenta

Near zero momentum the phase of every row is close to one. Over the ball of
radius `r` the mean square of the increment is at most `r³`, up to a power
of `log (1/r)` and the square of the size of the row, uniformly in the row
and in the rapidity.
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

namespace Joint

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type*} {R : ι → H →L[ℂ] H} {E : Equilibrium H}
  {ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)} {e : H}

/-- The points of the spectrum whose momentum is at most `r`. -/
def Model.ball (A : Model E R ρ) (r : ℝ) : Set X := {x | ‖A.angle x‖ ≤ r}

variable [MeasurableSpace X] [BorelSpace X]

omit [CompactSpace X] [T2Space X] in
lemma Model.ball_measurable (A : Model E R ρ) (r : ℝ) : MeasurableSet (A.ball r) :=
  measurableSet_le A.angle_measurable.norm measurable_const

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
lemma Model.ball_hat (A : Model E R ρ) {r : ℝ} (hr : 0 < r) : A.ball r ⊆ A.hatSet 0 (2*r) := by
  intro x hx
  have h : ‖A.angle x‖ ≤ r := hx
  change ‖A.angle x - ((0:ℝ) : AddCircle (2*Real.pi))‖ < 2*r
  rw [AddCircle.coe_zero,sub_zero]
  linarith

/-- The mass of a ball of momenta is at most proportional to its radius. -/
theorem Model.ball_mass (A : Model E R ρ) (he : ‖e‖ = 1) (hc : e ∈ E.core) {r : ℝ} (hr : 0 < r) :
    (cyclicLaw ρ e).real (A.ball r) ≤ (2 + 16*waveMass E e)*r := by
  let : IsProbabilityMeasure (cyclicLaw ρ e) := cyclicLaw_probability _ _ he
  have hw := waveMass_nonneg E e
  by_cases h : 2*r ≤ 1
  · have h₁ := (A.hat_arc (k₀ := 0) (by linarith : 0 < 2*r) h).mass he hc
    have h₂ := measureReal_mono (μ := cyclicLaw ρ e) (A.ball_hat hr)
    refine h₂.trans (h₁.trans ?_)
    nlinarith
  · push Not at h
    refine (measureReal_le_one (μ := cyclicLaw ρ e)).trans ?_
    nlinarith [mul_nonneg hw hr.le]

end Joint

namespace Kernel
open Joint Joint.RowFamily HalfLine

/-- The parameters of the window on an interval of momenta of length `ℓ` at the distance `σ - ℓ`
from zero. -/
lemma interval_parameters {J Z w : ℝ} (hJ : 1 ≤ J) (hZ : 0 ≤ Z) (hw : 0 ≤ w) (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ℓ σ N : ℝ}, 0 < ℓ → ℓ ≤ 1 → ℓ ≤ σ → 1 ≤ ℓ*N → ∃ L : ℝ,
      256*J*N ≤ L ∧
      Continuation.apertureCost Z p (3*N) (1/2) + 32*ℓ*w ≤ ℓ*L ∧
      Continuation.apertureCost Z p (3*N) (1/2) + 32*ℓ*w ≤ ℓ*σ^2*L ∧
      Joint.rate ℓ σ (HalfLine.budget (4*J) L)^2 ≤ C*(ℓ*σ^2)*(1+Real.log N)^10 := by
  obtain ⟨c,hc⟩ : ∃ c : ℝ, c = 256*J + 1 + 8*Z*12^p + 32*w := ⟨_,rfl⟩
  have hZp : 0 ≤ 8*Z*12^p := by positivity
  have hc₁ : 1 ≤ c := by rw [hc]; nlinarith
  have hlc : 0 ≤ Real.log c := Real.log_nonneg hc₁
  obtain ⟨b,hb⟩ : ∃ b : ℝ, b = 1 + Real.log c + (p+3) := ⟨_,rfl⟩
  have hb₀ : 0 < b := by rw [hb]; positivity
  refine ⟨256*((32+Real.exp 2)*(4*J)^2*b^5)^2,by positivity,?_⟩
  intro ℓ σ y hℓ hℓ₁ hσ hy
  have hy₁ : 1 ≤ y := by
    have h : 0 < y := pos_of_mul_pos_right (one_pos.trans_le hy) hℓ.le
    nlinarith
  have hly : 0 ≤ Real.log y := Real.log_nonneg hy₁
  have hap : Continuation.apertureCost Z p (3*y) (1/2) + 32*ℓ*w ≤ c*y^p := by
    unfold Continuation.apertureCost
    have h₁ : 2*(3*y)/(1-1/2) = 12*y := by ring
    have h₂ : 1 ≤ y^p := one_le_pow₀ hy₁
    rw [h₁,mul_pow,hc]
    have h₃ : 32*ℓ*w ≤ 32*w := by nlinarith
    have h₄ : 0 ≤ (256*J+1+32*w)*(y^p-1) := by
      have : 0 ≤ y^p-1 := by linarith
      positivity
    nlinarith
  have hcp : 0 ≤ c*y^p := by positivity
  refine ⟨c*y^(p+3),?_,hap.trans ?_,hap.trans ?_,?_⟩
  · have h₁ : 256*J ≤ c := by rw [hc]; linarith
    exact mul_le_mul h₁ (le_self_pow₀ hy₁ (by omega)) (by linarith) (by linarith)
  · have h₁ : ℓ*(c*y^(p+3)) = c*y^p*((ℓ*y)*y^2) := by ring
    rw [h₁]
    exact le_mul_of_one_le_right hcp (one_le_mul_of_one_le_of_one_le hy (one_le_pow₀ hy₁))
  · have h₁ : ℓ^3*(c*y^(p+3)) = c*y^p*(ℓ*y)^3 := by ring
    refine (le_mul_of_one_le_right hcp (one_le_pow₀ hy (n := 3))).trans ?_
    rw [← h₁]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc ℓ^3 = ℓ*ℓ^2 := by ring
      _ ≤ _ := by gcongr
  · have hl : 1 + Real.log (c*y^(p+3)) ≤ b*(1+Real.log y) := by
      rw [Real.log_mul (by linarith) (by positivity),Real.log_pow,hb]
      push_cast
      nlinarith [mul_nonneg hlc hly]
    have hl₀ : 0 ≤ 1 + Real.log (c*y^(p+3)) := by
      have : 0 ≤ Real.log (c*y^(p+3)) :=
        Real.log_nonneg (one_le_mul_of_one_le_of_one_le hc₁ (one_le_pow₀ hy₁))
      linarith
    rw [Joint.rate_square _ _ hℓ]
    have h₂ : HalfLine.budget (4*J) (c*y^(p+3)) ≤
        ((32+Real.exp 2)*(4*J)^2*b^5)*(1+Real.log y)^5 := by
      unfold HalfLine.budget
      calc _ ≤ (32+Real.exp 2)*(4*J)^2*(b*(1+Real.log y))^5 := by gcongr
        _ = _ := by ring
    have h₃ : 0 ≤ HalfLine.budget (4*J) (c*y^(p+3)) := by
      unfold HalfLine.budget; positivity
    calc _ ≤ 256*ℓ*σ^2*(((32+Real.exp 2)*(4*J)^2*b^5)*(1+Real.log y)^5)^2 := by gcongr
      _ = _ := by ring

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  {hS : IsDefiningSU S} {site : RowIndex d}
  {D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)} {m : ℕ} [NeZero m] {c : Flows} {hc : Periodic.width c + 1 ≤ m}
  {F : PhysicalFamily (square D hS (rank_bound site)) site}
  {g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1}
  {v : Fin n → ℝ}
  {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {ρ : C(Ω,ℂ) →⋆ₐ[ℂ] (g.form.H →L[ℂ] g.form.H)}

/-- **Increments on an interval of momenta.** -/
theorem interval_increment (X : FamilyRows hS D F hc g v)
    (hv : v ≠ 0)
    (hR : DoubleRows.Separated (registers F) S v)
    (he : ‖cellCharge hS D hc g v‖ = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Model g.equilibrium (X.family hv).operators ρ)
      (Dt : Transform ρ (cellCharge hS D hc g v)) (i : RowIndex d) (u : ℝ) {k₀ ℓ N : ℝ},
      0 < ℓ → ℓ ≤ 1 → 1 ≤ ℓ*N →
      (∫ w in A.interval k₀ ℓ, ‖1 - rowPhase A Dt i w u‖^2
          ∂cyclicLaw ρ (cellCharge hS D hc g v)) ≤
        C*(ℓ*(‖(k₀ : AddCircle (2*Real.pi))‖+ℓ)^2)*(1+Real.log N)^10*
          (Fusion.width i*(Fusion.width i+|u|))^2 := by
  let : IsProbabilityMeasure (cyclicLaw ρ (cellCharge hS D hc g v)) := cyclicLaw_probability _ _ he
  obtain ⟨J,Z,hJ,hZ,p,hwin⟩ := arc_window (ρ := ρ) X hv hR he
  have hwm := waveMass_nonneg g.equilibrium (cellCharge hS D hc g v)
  obtain ⟨C₁,hC₁,hpar⟩ := interval_parameters hJ hZ hwm p
  obtain ⟨C₂,hC₂⟩ : ∃ C₂, C₂ = 4*(1 + 8*waveMass g.equilibrium (cellCharge hS D hc g v)) :=
    ⟨_,rfl⟩
  have hC₂' : 0 < C₂ := by rw [hC₂]; positivity
  refine ⟨C₁+C₂,by positivity,?_⟩
  intro A Dt i u k₀ ℓ N hℓ hℓ₁ hN
  obtain ⟨σ,hσ⟩ : ∃ σ, σ = ‖(k₀ : AddCircle (2*Real.pi))‖+ℓ := ⟨_,rfl⟩
  have hℓσ : ℓ ≤ σ := by rw [hσ]; linarith [norm_nonneg (k₀ : AddCircle (2*Real.pi))]
  have hσ₀ : 0 < σ := by linarith
  have hN₁ : 1 ≤ N := by
    have h : 0 < N := pos_of_mul_pos_right (one_pos.trans_le hN) hℓ.le
    nlinarith
  have hσN : 1 ≤ σ*N := hN.trans (mul_le_mul_of_nonneg_right hℓσ (by linarith))
  rw [← hσ]
  have hsi : (1:ℝ) ≤ Fusion.width i := by
    rw [Fusion.width]; exact_mod_cast Nat.succ_pos _
  have hrl : 0 ≤ Real.log N := Real.log_nonneg hN₁
  have hG := rowPhase_model A Dt
  have hsub : A.interval k₀ ℓ ⊆ A.hatSet k₀ ℓ := fun w hw =>
    lt_of_le_of_lt (show _ ≤ ℓ/2 from hw) (by linarith)
  by_cases hcase : Fusion.width i + |u| ≤ N
  · obtain ⟨L,h₁,h₂,h₃,h₄⟩ := hpar hℓ hℓ₁ hℓσ hN
    have hψ := hwin A Dt (ψ := (A.interval k₀ ℓ).indicator 1) (k₀ := k₀) (hψ := ℓ) (T := 1/2)
      (M := N) (r := N) (L := L)
      (fun w => Set.indicator_le_self' (fun _ _ => zero_le_one) w)
      (ae_of_all _ fun w hw => Set.indicator_of_notMem (fun h => hw (hsub h)) _)
      hℓ hℓ₁ hN₁ le_rfl (by norm_num) hN₁
      (by rw [← hσ,← mul_pow]; exact one_le_pow₀ hσN)
      (by
        rw [← hσ,show ℓ*σ^2*N^3 = (ℓ*N)*(σ*N)^2 by ring]
        exact one_le_mul_of_one_le_of_one_le hN (one_le_pow₀ hσN)) h₁ h₂
      (by rw [← hσ]; exact h₃)
    have hi : i ∈ rowSupport d N := by
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_range.mpr ?_⟩
      have h₅ : ((i.2+1:ℕ):ℝ) ≤ 3*N := by
        have h₆ : ((i.2+1:ℕ):ℝ) = Fusion.width i := by rw [Fusion.width]; push_cast; rfl
        rw [h₆]
        linarith [abs_nonneg u]
      exact Nat.lt_of_succ_le (Nat.le_floor h₅)
    have hb := (hψ.1.size i hi u hcase).budget
    rw [← hσ,withDensity_indicator_one (A.interval_measurable k₀ ℓ)] at hb
    refine hb.trans ?_
    rw [show Joint.rate ℓ σ (HalfLine.budget (4*J) L)*Fusion.width i*(Fusion.width i+|u|) =
      Joint.rate ℓ σ (HalfLine.budget (4*J) L)*(Fusion.width i*(Fusion.width i+|u|)) by ring,
      mul_pow]
    refine mul_le_mul_of_nonneg_right (h₄.trans ?_) (sq_nonneg _)
    gcongr
    linarith
  · push Not at hcase
    have h₁ : ∀ w, ‖1 - rowPhase A Dt i w u‖^2 ≤ 4 := fun w => by
      have h := norm_sub_le (1:ℂ) (rowPhase A Dt i w u)
      rw [norm_one,hG.unit] at h
      nlinarith [norm_nonneg (1 - rowPhase A Dt i w u)]
    have h₂ : (∫ w in A.interval k₀ ℓ, ‖1 - rowPhase A Dt i w u‖^2
        ∂cyclicLaw ρ (cellCharge hS D hc g v)) ≤
          4*(cyclicLaw ρ (cellCharge hS D hc g v)).real (A.interval k₀ ℓ) := by
      refine (integral_mono_of_nonneg (ae_of_all _ fun w => sq_nonneg _)
        (integrable_const (4:ℝ)) (ae_of_all _ h₁)).trans (le_of_eq ?_)
      rw [setIntegral_const,smul_eq_mul,mul_comm]
    have h₃ := (measureReal_mono (μ := cyclicLaw ρ (cellCharge hS D hc g v)) hsub).trans
      ((A.hat_arc (k₀ := k₀) hℓ hℓ₁).mass he (g.embed_local _))
    have h₄ : 1 ≤ σ*(Fusion.width i+|u|) :=
      hσN.trans (mul_le_mul_of_nonneg_left hcase.le hσ₀.le)
    refine h₂.trans ?_
    have h₅ : 1 ≤ σ^2*(Fusion.width i*(Fusion.width i+|u|))^2 := by
      have h₆ : 1 ≤ σ*(Fusion.width i*(Fusion.width i+|u|)) := by nlinarith
      nlinarith
    have h₇ : (1:ℝ) ≤ (1+Real.log N)^10 := one_le_pow₀ (by linarith)
    calc _ ≤ C₂*ℓ*1 := by rw [hC₂]; linarith
      _ ≤ C₂*ℓ*(σ^2*(Fusion.width i*(Fusion.width i+|u|))^2) := by gcongr
      _ = C₂*(ℓ*σ^2)*1*(Fusion.width i*(Fusion.width i+|u|))^2 := by ring
      _ ≤ (C₁+C₂)*(ℓ*σ^2)*(1+Real.log N)^10*(Fusion.width i*(Fusion.width i+|u|))^2 := by
        gcongr
        linarith

/-- **Increments on a ball of momenta.** -/
theorem ball_increment (X : FamilyRows hS D F hc g v)
    (hv : v ≠ 0)
    (hR : DoubleRows.Separated (registers F) S v)
    (he : ‖cellCharge hS D hc g v‖ = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Model g.equilibrium (X.family hv).operators ρ)
      (Dt : Transform ρ (cellCharge hS D hc g v)) (i : RowIndex d) (u : ℝ) {r : ℝ},
      0 < r → r ≤ 1/2 →
      (∫ w in A.ball r, ‖1 - rowPhase A Dt i w u‖^2 ∂cyclicLaw ρ (cellCharge hS D hc g v)) ≤
        C*r^3*(1+Real.log (1/r))^10*(Fusion.width i*(Fusion.width i+|u|))^2 := by
  obtain ⟨C,hC,h⟩ := interval_increment (ρ := ρ) X hv hR he
  refine ⟨8*C,by positivity,fun A Dt i u r hr hr' => ?_⟩
  have h₁ := h A Dt i u (k₀ := 0) (ℓ := 2*r) (N := 1/r) (by linarith) (by linarith)
    (by field_simp; norm_num)
  have hset : A.interval 0 (2*r) = A.ball r := by
    ext w
    simp only [Model.interval,Model.ball,Set.mem_setOf_eq,AddCircle.coe_zero,sub_zero]
    rw [mul_div_cancel_left₀ r two_ne_zero]
  have h₂ : ‖((0:ℝ) : AddCircle (2*Real.pi))‖ + 2*r = 2*r := by
    rw [AddCircle.coe_zero,norm_zero,zero_add]
  rw [hset,h₂] at h₁
  refine h₁.trans (le_of_eq ?_)
  ring

end Kernel
end Kpz.ThermalPressure
