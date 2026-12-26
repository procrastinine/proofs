import Kpz.ThermalPressure.IntervalEnergy
import Kpz.ThermalPressure.RowSampler

/-!
# The band approximation with bounded rapidities

The band approximation of the time frequency is cut at a rapidity `U`. On an interval of momenta the
phase of the remaining rows is close to the one of the time evolution: one minus the damped cosine of
their difference is small on average. The error has the loss, the resolution of the frequency and the
removed rapidities as its three parts, and each of them is at most the square of the momentum factor
times a power of the scales. The removed part is estimated through its second moment, because a first
moment would give only one power of the momentum factor.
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

section Cut
variable {d : ℕ} {M A U : ℝ} {r : ℕ} {f : RowIndex d × ℝ → ℝ}

/-- The part of a density with rapidities at most `U`. -/
def low (U : ℝ) (f : RowIndex d × ℝ → ℝ) (z : RowIndex d × ℝ) : ℝ := if |z.2| ≤ U then f z else 0

/-- The part of a density with rapidities larger than `U`. -/
def high (U : ℝ) (f : RowIndex d × ℝ → ℝ) (z : RowIndex d × ℝ) : ℝ := if |z.2| ≤ U then 0 else f z

lemma low_add_high (z : RowIndex d × ℝ) : low U f z + high U f z = f z := by
  unfold low high; split_ifs <;> simp

private lemma region : MeasurableSet {z : RowIndex d × ℝ | |z.2| ≤ U} :=
  measurableSet_le measurable_snd.abs measurable_const

lemma BandBound.low (h : BandBound M A r f) (hM : 0 < M) (hA : 0 ≤ A) :
    BandBound M A r (low U f) := by
  refine ⟨Measurable.ite region h.measurable measurable_const,fun z hz => ?_,fun z => ?_⟩
  · unfold ThermalPressure.low; rw [h.support z hz,ite_self]
  · unfold ThermalPressure.low
    split_ifs
    · exact h.decay z
    · rw [abs_zero]; positivity

/-- The removed part gains a factor `1/U`. -/
lemma BandBound.high (h : BandBound M A 1 f) (hM : 0 < M) (hA : 0 ≤ A) (hU : 0 < U) :
    BandBound M (A/U) 0 (high U f) := by
  refine ⟨Measurable.ite region measurable_const h.measurable,fun z hz => ?_,fun z => ?_⟩
  · unfold ThermalPressure.high; rw [h.support z hz,ite_self]
  · unfold ThermalPressure.high
    split_ifs with hz
    · rw [abs_zero]; positivity
    · push Not at hz
      refine (h.decay z).trans ?_
      have h₁ : U ≤ M+|z.2| := by linarith
      rw [add_zero,div_div,pow_succ,mul_comm U]
      gcongr

end Cut

/-- One minus a damped cosine of the difference of two phases, when a part `H` of the second phase
has been removed. -/
lemma distance_pointwise {t ω B H Y L : ℝ} (ht : 0 ≤ t) (hL : 0 ≤ L) (hB : B = Y + H) :
    1 - Real.exp (-L)*Real.cos (t*ω - t*Y) ≤ t*|ω - B| + t^2*(H^2/2) + L := by
  obtain ⟨θ,hθ⟩ : ∃ θ, θ = t*ω - t*Y := ⟨_,rfl⟩
  have h₁ : (1 - Real.exp (-L))*Real.cos θ ≤ L := by
    have h₂ := Real.add_one_le_exp (-L)
    have h₃ : 0 ≤ 1 - Real.exp (-L) := by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hL)]
    exact (mul_le_of_le_one_right h₃ (Real.cos_le_one θ)).trans (by linarith)
  have h₂ : Real.cos (t*H) - Real.cos θ ≤ t*|ω - B| := by
    refine (le_abs_self _).trans ((Real.abs_cos_sub_cos_le _ _).trans (le_of_eq ?_))
    rw [show t*H - θ = -(t*(ω - B)) by rw [hθ,hB]; ring,abs_neg,abs_mul,abs_of_nonneg ht]
  have h₃ := Real.one_sub_sq_div_two_le_cos (x := t*H)
  rw [← hθ]
  linarith [show (1 - Real.exp (-L))*Real.cos θ = Real.cos θ - Real.exp (-L)*Real.cos θ by ring,
    show (t*H)^2/2 = t^2*(H^2/2) by ring]

namespace RowSum
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The density of the rows used at the time `t`: the band approximation at the width `M`, cut at
the rapidity `U`. -/
def cutDensity (P W : Family d) (C : Cutoff) (M U t : ℝ) (z : RowIndex d × ℝ) : ℝ :=
  t*low U (bandDensity P W 1 C M) z

/-- The phase of a density. -/
def phaseOf (G : RowIndex d → Ω → ℂ → ℂ) (b : RowIndex d × ℝ → ℝ) : Ω → ℝ :=
  Cut.weighted (rowMeasure d) b (angle G)

/-- The loss of a density. -/
def lossOf (G : RowIndex d → Ω → ℂ → ℂ) (b : RowIndex d × ℝ → ℝ) : Ω → ℝ :=
  Cut.weighted (rowMeasure d) (fun z => |b z|) (lossAt G)

variable {G : RowIndex d → Ω → ℂ → ℂ} {μ : Measure Ω} [IsFiniteMeasure μ]
  (hu : ∀ i w (u : ℝ), ‖G i w u‖ = 1)
  (hm : Measurable fun z : Ω × (RowIndex d × ℝ) => G z.2.1 z.1 z.2.2)

include hu hm in
/-- The second moment of the sine of a phase is at most that of the increment. -/
lemma angle_second (x : RowIndex d × ℝ) :
    ∫ w, angle G w x^2 ∂μ ≤ ∫ w, ‖1 - G x.1 w x.2‖^2 ∂μ := by
  have hme : Measurable fun w => G x.1 w x.2 :=
    hm.comp (measurable_id.prodMk (measurable_const (a := (x.1,x.2))))
  refine integral_mono_of_nonneg (ae_of_all _ fun w => sq_nonneg _)
    ((integrable_const ((2:ℝ)^2)).mono' ((measurable_const.sub hme).norm.pow_const
      2).aestronglyMeasurable (ae_of_all _ fun w => ?_)) (ae_of_all _ fun w => ?_)
  · have h₅ := norm_sub_le (1:ℂ) (G x.1 w x.2)
    rw [norm_one,hu] at h₅
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
  · dsimp only
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have h₅ : angle G w x = -(1 - G x.1 w x.2).im := by
      rw [Complex.sub_im,Complex.one_im]; unfold angle; ring
    rw [h₅,abs_neg]
    exact Complex.abs_im_le_norm _

include hu hm in
/-- The mean of the loss, from the second moments of the increments of the rows. -/
lemma loss_mean {M A E t : ℝ} {f : RowIndex d × ℝ → ℝ} (hf : BandBound M A 1 f) (hM : 2 ≤ M)
    (hA : 0 ≤ A) (ht : 0 ≤ t) (hE₀ : 0 ≤ E)
    (hE : ∀ i (u : ℝ), ∫ w, ‖1 - G i w u‖^2 ∂μ ≤ E*(Fusion.width i*(Fusion.width i+|u|))^2) :
    Integrable (lossOf G fun z => t*f z) μ ∧
      ∫ w, lossOf G (fun z => t*f z) w ∂μ ≤ t*(243*d*Real.pi*A)*M*E := by
  have hmass := hf.mass hM hA
  have hint : Integrable (fun z => |t*f z|) (rowMeasure d) := (hmass.1.const_mul t).abs
  obtain ⟨h₁,h₂,h₃⟩ := weighted_mean (μ := μ) hint (g := lossAt G) (A := 2) (lossAt_measurable hm)
    (fun w z => by rw [abs_of_nonneg (lossAt_bounds hu w z).1]; exact (lossAt_bounds hu w z).2)
  refine ⟨h₁,h₂.trans_le ?_⟩
  have hmom := hf.moment hM hA (p := 2) (by norm_num)
  have hloss (z : RowIndex d × ℝ) : ∫ w, lossAt G w z ∂μ ≤ 81/2*M^2*E*(M+|z.2|)^2 ∨ f z = 0 := by
    by_cases hz : Fusion.width z.1 ∈ Set.Icc (M-1) (2*M+1)
    swap
    · exact Or.inr (hf.support z hz)
    left
    have h₄ (w : Ω) : lossAt G w z = ‖1 - G z.1 w z.2‖^2/2 := by
      have h₅ := hu z.1 w z.2
      rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_one,Complex.normSq_eq_norm_sq,h₅,
        one_mul,Complex.conj_re]
      unfold lossAt
      ring
    simp only [h₄]
    rw [integral_div]
    have h₅ := hE z.1 z.2
    have hw₀ : 0 ≤ Fusion.width z.1 := by unfold Fusion.width; positivity
    have h₆ : Fusion.width z.1*(Fusion.width z.1+|z.2|) ≤ 3*M*(3*(M+|z.2|)) := by
      have := hz.2
      have := abs_nonneg z.2
      gcongr <;> linarith
    have h₇ := pow_le_pow_left₀ (by positivity) h₆ 2
    calc _ ≤ E*(Fusion.width z.1*(Fusion.width z.1+|z.2|))^2/2 := by gcongr
      _ ≤ E*(3*M*(3*(M+|z.2|)))^2/2 := by gcongr
      _ = _ := by ring
  have hpt (z : RowIndex d × ℝ) : |t*f z| * ∫ w, lossAt G w z ∂μ ≤
      t*(81/2*M^2*E)*(|f z| * (M+|z.2|)^2) := by
    rw [abs_mul,abs_of_nonneg ht]
    rcases hloss z with h | h
    · calc _ ≤ t*|f z| *(81/2*M^2*E*(M+|z.2|)^2) := by gcongr
        _ = _ := by ring
    · rw [h]; simp
  refine (integral_mono h₃ (hmom.1.const_mul _) hpt).trans ?_
  rw [integral_const_mul]
  have hM₀ : 0 < M := by linarith
  calc _ ≤ t*(81/2*M^2*E)*((3*d*Real.pi)*A/M^(2+1-2)) := by
        gcongr
        exact hmom.2
    _ = t*(243/2*d*Real.pi*A)*M*E := by
        rw [show 2+1-2 = 1 from rfl,pow_one]; field_simp; ring
    _ ≤ _ := by
        have : 0 ≤ t*(d*Real.pi*A)*M*E := by positivity
        linarith

include hu hm in
lemma phase_split {U : ℝ} {f : RowIndex d × ℝ → ℝ} (h₁ : Integrable (low U f) (rowMeasure d))
    (h₂ : Integrable (high U f) (rowMeasure d)) (w : Ω) :
    phaseOf G f w = phaseOf G (low U f) w + phaseOf G (high U f) w := by
  have hg (w : Ω) : Measurable (angle G w) := (phase_measurable hm).comp measurable_prodMk_left
  have h₃ := integrable_weighted_at h₁ hg (angle_unit hu) w
  have h₄ := integrable_weighted_at h₂ hg (angle_unit hu) w
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun z => ?_)) (integral_add h₃ h₄)
  change f z*angle G w z = low U f z*angle G w z + high U f z*angle G w z
  rw [← add_mul,low_add_high]

omit [MeasurableSpace Ω] in
lemma phase_smul (t : ℝ) (b : RowIndex d × ℝ → ℝ) (w : Ω) :
    phaseOf G (fun z => t*b z) w = t*phaseOf G b w := by
  unfold phaseOf Cut.weighted
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun z => mul_assoc _ _ _)

end RowSum

/-- The arithmetic of the three errors. -/
private lemma cut_error {t M U P J E e c D ℓ Λ₁₀ Λ K₁ K₂ z : ℝ} {d : ℕ} (ht : 0 ≤ t) (hM : 4 ≤ M)
    (hU : M ≤ U) (hP : 0 ≤ P) (hJ : 0 ≤ J) (hℓ : 0 ≤ ℓ) (hΛ : 0 ≤ Λ) (hK₁ : 0 ≤ K₁) (hD : 0 ≤ D)
    (hz : 0 ≤ z) (hE : E ≤ K₁*ℓ*P*Λ₁₀) (h₁₀ : Λ₁₀ ≤ Λ)
    (he : e ≤ K₂*(P*(1+J*M)*Λ + z)*ℓ) :
    t*e + 2*t^2*(c^2*E/(U*M)) + t*(243*d*Real.pi*D)*M*E ≤
      (max K₂ 0 + 2*c^2*K₁ + 243*d*Real.pi*D*K₁)*ℓ*
        (P*Λ*(t*(1+(J+1)*M) + t^2/(U*M)) + t*z) := by
  have hM₀ : 0 < M := by linarith
  have hU₀ : 0 < U := by linarith
  have hE' : E ≤ K₁*ℓ*P*Λ := hE.trans (mul_le_mul_of_nonneg_left h₁₀ (by positivity))
  have h₁ : t*e ≤ max K₂ 0*ℓ*(P*Λ*(t*(1+(J+1)*M)) + t*z) := by
    have h₂ : K₂*(P*(1+J*M)*Λ + z)*ℓ ≤ max K₂ 0*(P*(1+(J+1)*M)*Λ + z)*ℓ := by
      have h₃ : 0 ≤ P*(1+J*M)*Λ + z := by positivity
      have h₄ : P*(1+J*M)*Λ + z ≤ P*(1+(J+1)*M)*Λ + z := by
        gcongr
        linarith
      calc _ ≤ max K₂ 0*(P*(1+J*M)*Λ + z)*ℓ := by gcongr; exact le_max_left _ _
        _ ≤ _ := by gcongr
    calc _ ≤ t*(max K₂ 0*(P*(1+(J+1)*M)*Λ + z)*ℓ) := by gcongr; exact he.trans h₂
      _ = _ := by ring
  have h₂ : 2*t^2*(c^2*E/(U*M)) ≤ 2*c^2*K₁*ℓ*(P*Λ*(t^2/(U*M))) := by
    calc _ ≤ 2*t^2*(c^2*(K₁*ℓ*P*Λ)/(U*M)) := by gcongr
      _ = _ := by ring
  have hc₀ : 0 ≤ 243*d*Real.pi*D := by positivity
  have h₃ : t*(243*d*Real.pi*D)*M*E ≤ 243*d*Real.pi*D*K₁*ℓ*(P*Λ*(t*(1+(J+1)*M))) := by
    calc _ ≤ t*(243*d*Real.pi*D)*M*(K₁*ℓ*P*Λ) := by gcongr
      _ = 243*d*Real.pi*D*K₁*ℓ*(P*Λ*(t*M)) := by ring
      _ ≤ _ := by
        have : t*M ≤ t*(1+(J+1)*M) := by
          refine mul_le_mul_of_nonneg_left ?_ ht
          nlinarith [mul_nonneg hJ hM₀.le]
        gcongr
  have p₁ : 0 ≤ P*Λ*(t*(1+(J+1)*M)) := by positivity
  have p₂ : 0 ≤ P*Λ*(t^2/(U*M)) := by positivity
  have p₃ : 0 ≤ t*z := by positivity
  have p₄ : 0 ≤ max K₂ 0*ℓ := mul_nonneg (le_max_right _ _) hℓ
  have p₅ : 0 ≤ 2*c^2*K₁*ℓ := by positivity
  have p₆ : 0 ≤ 243*d*Real.pi*D*K₁*ℓ := by positivity
  have q₁ := mul_nonneg p₄ p₂
  have q₂ := mul_nonneg p₅ p₁
  have q₃ := mul_nonneg p₅ p₃
  have q₄ := mul_nonneg p₆ p₂
  have q₅ := mul_nonneg p₆ p₃
  linarith [show (max K₂ 0 + 2*c^2*K₁ + 243*d*Real.pi*D*K₁)*ℓ*
        (P*Λ*(t*(1+(J+1)*M) + t^2/(U*M)) + t*z) =
      max K₂ 0*ℓ*(P*Λ*(t*(1+(J+1)*M)) + t*z) + 2*c^2*K₁*ℓ*(P*Λ*(t^2/(U*M))) +
      243*d*Real.pi*D*K₁*ℓ*(P*Λ*(t*(1+(J+1)*M))) +
      max K₂ 0*ℓ*(P*Λ*(t^2/(U*M))) + 2*c^2*K₁*ℓ*(P*Λ*(t*(1+(J+1)*M))) + 2*c^2*K₁*ℓ*(t*z) +
      243*d*Real.pi*D*K₁*ℓ*(P*Λ*(t^2/(U*M))) + 243*d*Real.pi*D*K₁*ℓ*(t*z) by ring]

namespace Kernel
open Joint Joint.RowFamily HalfLine

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  {hS : IsDefiningSU S} {site : RowIndex d}
  {D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)} {m : ℕ} [NeZero m] {c κ : Flows}
  {hc : Periodic.width c + 1 ≤ m}
  {F : PhysicalFamily (square D hS (rank_bound site)) site}
  {g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1}
  {v : Fin n → ℝ} {T : Fusion.AtomTable}
  {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {ρ : C(Ω,ℂ) →⋆ₐ[ℂ] (g.form.H →L[ℂ] g.form.H)}

/-- The density of the rows for the flow `κ` during the time `t`. -/
abbrev TimeWeight.density (ϑ : TimeWeight F T hc κ) (C : Cutoff) (M U t : ℝ) :
    RowIndex d × ℝ → ℝ := RowSum.cutDensity (Rows.tiltWeight F T hc) ϑ.W C M U t

lemma TimeWeight.density_bound (ϑ : TimeWeight F T hc κ) (C : Cutoff) :
    ∃ D : ℝ, 0 < D ∧ ∀ M : ℝ, 2 ≤ M →
      BandBound M D 1 (bandDensity (Rows.tiltWeight F T hc) ϑ.W 1 C M) := by
  obtain ⟨D,hD,h⟩ := ϑ.law.envelope C
  exact ⟨D,hD,fun M hM => (h M hM).1⟩

/-- **The time frequency and the phase of the rows with bounded rapidities**, on an interval of
momenta. -/
theorem interval_distance (hF : Canonical hS D F)
    (hT : F.spectrum T) (hκ : Periodic.width κ + 1 ≤ m)
    (ϑ : TimeWeight F T hc κ)
    (X : FamilyRows hS D F hc g v) (hv : v ≠ 0)
    (hR : DoubleRows.Separated (registers F) S v)
    (he : ‖cellCharge hS D hc g v‖ = 1) (C : Cutoff) (a L : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (A : Model g.equilibrium (X.family hv).operators ρ)
      (Dt : Transform ρ (cellCharge hS D hc g v)),
      ∀ {N k₀ ℓ M U t : ℝ}, 1 ≤ ℓ*N^a → ℓ ≤ 1 → 4 ≤ M →
      Fusion.width site ≤ M → M ≤ N → M ≤ U → 0 ≤ t →
      ∀ ω : Ω → ℝ, IsFrequency hS D Dt κ ω →
      (∫ w in A.interval k₀ ℓ, (1 -
        Real.exp (-RowSum.lossOf (rowPhase A Dt) (ϑ.density C M U t) w)*
          Real.cos (t*ω w - RowSum.phaseOf (rowPhase A Dt) (ϑ.density C M U t) w))
            ∂cyclicLaw ρ (cellCharge hS D hc g v)) ≤
        K*ℓ*(chordSup k₀ ℓ^2*(1+Real.log N)^14*(t*(1+(‖(ϑ.J : ℂ)‖+1)*M) + t^2/(U*M)) +
          t*(1/N^L)) := by
  obtain ⟨C₁,hC₁,hinc⟩ := interval_increment (ρ := ρ) X hv hR he
  obtain ⟨C₂,hres⟩ := interval_resolution_time (ρ := ρ) hF hT hκ ϑ X hv hR he C a L
  obtain ⟨D₀,hD₀,hband⟩ := ϑ.density_bound C
  obtain ⟨c₀,hc₀⟩ : ∃ c₀ : ℝ, c₀ = 27*(d+1)*Real.pi*D₀ := ⟨_,rfl⟩
  obtain ⟨K₁,hK₁⟩ : ∃ K₁ : ℝ, K₁ = C₁*(3*Real.pi/2)^2*(a+1)^10 := ⟨_,rfl⟩
  have hK₁₀ : 0 < K₁ := by rw [hK₁]; positivity
  have hd₀ : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨max C₂ 0 + 2*c₀^2*K₁ + 243*d*Real.pi*D₀*K₁,by
    have : 0 ≤ max C₂ 0 := le_max_right _ _
    positivity,?_⟩
  intro A Dt N k₀ ℓ M U t hℓN hℓ₁ hM hwidth hMN hMU ht ω hω
  have hM₀ : 0 < M := by linarith
  have hU₀ : 0 < U := by linarith
  have hN : 4 ≤ N := hM.trans hMN
  have hrl : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hℓ : 0 < ℓ := by
    by_contra h
    have : ℓ*N^a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) (by positivity)
    linarith
  have hfin : IsFiniteMeasure (cyclicLaw ρ (cellCharge hS D hc g v)) := by
    unfold cyclicLaw; infer_instance
  obtain ⟨μ,hμ⟩ : ∃ μ, μ = (cyclicLaw ρ (cellCharge hS D hc g v)).restrict (A.interval k₀ ℓ) :=
    ⟨_,rfl⟩
  have hfinμ : IsFiniteMeasure μ := by rw [hμ]; infer_instance
  obtain ⟨G,hGd⟩ : ∃ G, G = rowPhase A Dt := ⟨_,rfl⟩
  have hG : RowModel A G := by rw [hGd]; exact rowPhase_model A Dt
  obtain ⟨f,hf⟩ : ∃ f, f = bandDensity (Rows.tiltWeight F T hc) ϑ.W 1 C M := ⟨_,rfl⟩
  have hfb : BandBound M D₀ 1 f := by rw [hf]; exact hband M (by linarith)
  have hlb : BandBound M D₀ 1 (low U f) := hfb.low hM₀ hD₀.le
  have hhb : BandBound M (D₀/U) 0 (high U f) := hfb.high hM₀ hD₀.le hU₀
  obtain ⟨Λ₁,hΛ₁⟩ : ∃ Λ₁, Λ₁ = (1+Real.log (N^a))^10 := ⟨_,rfl⟩
  have hΛ₀ : 0 ≤ Λ₁ := by rw [hΛ₁,Real.log_pow]; positivity
  have hΛ : Λ₁ ≤ (a+1)^10*(1+Real.log N)^14 := by
    rw [hΛ₁,Real.log_pow]
    calc (1+a*Real.log N)^10 ≤ ((a+1)*(1+Real.log N))^10 := by
          refine pow_le_pow_left₀ (by positivity) ?_ 10
          nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) hrl]
      _ = (a+1)^10*(1+Real.log N)^10 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith) (by norm_num)) (by positivity)
  obtain ⟨E,hE⟩ : ∃ E, E = C₁*(ℓ*(‖(k₀ : AddCircle (2*Real.pi))‖+ℓ)^2)*Λ₁ := ⟨_,rfl⟩
  have hE₀ : 0 ≤ E := by rw [hE]; positivity
  have hEP : E ≤ K₁*ℓ*chordSup k₀ ℓ^2*(Λ₁/(a+1)^10) := by
    have hσ : (‖(k₀ : AddCircle (2*Real.pi))‖+ℓ)^2 ≤ (3*Real.pi/2)^2*chordSup k₀ ℓ^2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (chordSup_ge k₀ hℓ hℓ₁) 2
    rw [hE,hK₁]
    calc _ ≤ C₁*(ℓ*((3*Real.pi/2)^2*chordSup k₀ ℓ^2))*Λ₁ := by gcongr
      _ = _ := by field_simp
  have hinc' (i : RowIndex d) (u : ℝ) : ∫ w, ‖1 - G i w u‖^2 ∂μ ≤
      E*(Fusion.width i*(Fusion.width i+|u|))^2 := by
    rw [hμ,hGd,hE,hΛ₁]
    exact hinc A Dt i u hℓ hℓ₁ hℓN
  have hangle (x : RowIndex d × ℝ) : ∫ w, RowSum.angle G w x^2 ∂μ ≤
      (√E)^2*(Fusion.width x.1*(Fusion.width x.1+|x.2|))^2 := by
    rw [Real.sq_sqrt hE₀]
    exact (RowSum.angle_second hG.unit hG.measurable x).trans (hinc' x.1 x.2)
  have hgm := RowSum.phase_measurable hG.measurable
  have hg₁ := RowSum.angle_unit hG.unit
  obtain ⟨-,hH₁,hH₂⟩ := hhb.multiplier (μ := μ) (by linarith) (by positivity) hgm hg₁
    (ae_of_all _ hangle)
  obtain ⟨hL₁,hL₂⟩ := RowSum.loss_mean (μ := μ) hG.unit hG.measurable hlb (by linarith) hD₀.le ht
    hE₀ hinc'
  obtain ⟨hr₁,hr₂⟩ := hres A Dt (k₀ := k₀) (by linarith : 2 ≤ N) hℓN hℓ₁ (by linarith : 2 ≤ M)
    hwidth hMN ω hω
  rw [div_le_iff₀ hℓ] at hr₂
  obtain ⟨B,hB⟩ : ∃ B, B = RowSum.phaseOf G f := ⟨_,rfl⟩
  obtain ⟨H,hH⟩ : ∃ H, H = RowSum.phaseOf G (high U f) := ⟨_,rfl⟩
  have hband' : RowSum.band (fun j => (RowFamily.extend A Dt j).F) (Rows.tiltWeight F T hc)
      ϑ.W 1 C M = B := by rw [hB,hf,hGd]; rfl
  rw [hband',← hμ] at hr₂
  unfold IntegrableOn at hr₁
  rw [hband',← hμ] at hr₁
  change Integrable (fun w => RowSum.phaseOf G (high U f) w^2) μ at hH₁
  change ∫ w, RowSum.phaseOf G (high U f) w^2 ∂μ ≤ _ at hH₂
  rw [← hH] at hH₁ hH₂
  have hsplit (w : Ω) : B w = RowSum.phaseOf G (low U f) w + H w := by
    rw [hB,hH]
    exact RowSum.phase_split hG.unit hG.measurable (hlb.mass (by linarith) hD₀.le).1
      (hhb.mass (by linarith) (by positivity)).1 w
  have hcut (w : Ω) : RowSum.phaseOf G (ϑ.density C M U t) w = t*RowSum.phaseOf G (low U f) w := by
    rw [hf]; exact RowSum.phase_smul t _ w
  have hloss (w : Ω) : RowSum.lossOf G (ϑ.density C M U t) w =
      RowSum.lossOf G (fun z => t*low U f z) w := by rw [hf]; rfl
  have hloss₀ (w : Ω) : 0 ≤ RowSum.lossOf G (fun z => t*low U f z) w :=
    integral_nonneg fun z => mul_nonneg (abs_nonneg _) (RowSum.lossAt_bounds hG.unit w z).1
  have hdom (w : Ω) : 1 - Real.exp (-RowSum.lossOf G (ϑ.density C M U t) w)*
      Real.cos (t*ω w - RowSum.phaseOf G (ϑ.density C M U t) w) ≤
      t*|ω w - B w| + t^2*(H w^2/2) + RowSum.lossOf G (fun z => t*low U f z) w := by
    rw [hcut,hloss]
    exact distance_pointwise ht (hloss₀ w) (hsplit w)
  have hi₁ : Integrable (fun w => t*|ω w - B w|) μ := hr₁.abs.const_mul t
  have hi₂ : Integrable (fun w => t^2*(H w^2/2)) μ := (hH₁.div_const 2).const_mul _
  rw [← hGd,← hμ]
  refine (integral_mono_of_nonneg (ae_of_all _ fun w => ?_)
    ((hi₁.add hi₂).add hL₁) (ae_of_all _ hdom)).trans ?_
  · simp only [Pi.zero_apply]
    rw [sub_nonneg,hloss]
    exact (mul_le_of_le_one_right (Real.exp_nonneg _) (Real.cos_le_one _)).trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hloss₀ w)))
  rw [integral_add' (hi₁.add hi₂) hL₁,integral_add' hi₁ hi₂,integral_const_mul,integral_const_mul,
    integral_div]
  have hquad : (∫ w, H w^2 ∂μ)/2 ≤ 2*(c₀^2*E/(U*M)) := by
    have h₁ : ∫ w, H w^2 ∂μ ≤ c₀^2*E/U^2 := by
      refine hH₂.trans (le_of_eq ?_)
      rw [hc₀,pow_zero,div_one]
      calc _ = (27*(d+1)*Real.pi*D₀/U)^2*(√E)^2 := by ring
        _ = _ := by rw [Real.sq_sqrt hE₀]; ring
    have h₂ : c₀^2*E/U^2 ≤ c₀^2*E/(U*M) := by
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      rw [sq]; exact mul_le_mul_of_nonneg_left hMU hU₀.le
    have h₃ : 0 ≤ c₀^2*E/(U*M) := by positivity
    linarith
  have hfinal := cut_error (d := d) (c := c₀) (Λ₁₀ := Λ₁/(a+1)^10) (Λ := (1+Real.log N)^14) ht hM hMU
    (sq_nonneg (chordSup k₀ ℓ)) (norm_nonneg (ϑ.J:ℂ)) hℓ.le (by positivity) hK₁₀.le hD₀.le
    (by positivity : 0 ≤ 1/N^L) hEP (by
      rw [div_le_iff₀ (by positivity),mul_comm]; exact hΛ) hr₂
  refine le_trans ?_ hfinal
  have h₁ := mul_le_mul_of_nonneg_left hquad (sq_nonneg t)
  linarith

end Kernel
end Kpz.ThermalPressure
