import Kpz.ModeExclusion.Sheet
import Kpz.ModeExclusion.Compound

/-!
# The ballistic exclusion test for variational growth modes

The stationary KPZ transition in the paper uses Brownian initial
heights and an independent Airy sheet. The analysis below uses
only the stated unit-interval moments and the two-endpoint variational
formula. It allows arbitrary fixed changes of the space and time
units, either orientation of the spatial coordinate, and any drift.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion

open scoped ENNReal NNReal RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ}
variable {r : ℝ≥0}

open Growth

/-- At time t = b³ a mode uses distance scale L b² and height
scale A b. Shifts and reflections are absorbed into the two sections
of the sheet. Each pair of block measurements may have its own
realization of the initial and sheet noises. -/
structure VariationalMode (μ : Measure Ω) (Z : Process Ω) (w : ℝ) (r : ℝ≥0) : Prop where
  stationary : Stationary μ Z r
  transition : ∃ (L A C : ℝ) (v : ℝ≥0), 0 < L ∧ 0 < A ∧ 0 ≤ C ∧
    ∀ t x : ℝ, 0 < t →
      ∃ (b : ℝ) (_ : 0 < b) (_ : b^3 = t)
        (U V : Type) (_ : MeasurableSpace U) (_ : MeasurableSpace V)
        (P : Measure U) (Q : Measure V) (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q)
        (D : Sheet P Q r v (x-w*t) (L*b^2) (A*b) C),
        IdentDistrib (change Z t x) D.difference μ (P.prod Q)

omit [IsProbabilityMeasure μ] in
theorem VariationalMode.resamples {Z : Process Ω} {w : ℝ}
    (h : VariationalMode μ Z w r) : Resampled μ Z w r := by
  obtain ⟨L,A,C,v,hl,ha,hc,ht⟩ := h.transition
  intro δ hδ
  let g := δ/(2*L)
  have hg : 0 < g := by unfold g; positivity
  refine ⟨2*(2*sheetCost v C/g^12),?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop ((1/g)^3),
    eventually_ge_atTop (2*(r:ℝ)/δ)] with t ht' ht₁ ht₂ y hy
  obtain ⟨b,hb,he,U,V,mU,mV,P,Q,p,q,D,hd⟩ := ht t (t*y) ht'
  have hr : 1 ≤ g*b := by
    rw [mul_comm,← div_le_iff₀ hg]
    by_contra! h'
    have hu := pow_lt_pow_left₀ h' hb.le (by decide : 3 ≠ 0)
    linarith
  have hw : δ*t ≤ |t*y-w*t| := by
    rw [show t*y-w*t = (y-w)*t by ring,abs_mul,abs_of_pos ht']
    exact mul_le_mul_of_nonneg_right hy ht'.le
  have hx : 2*(r:ℝ) ≤ |t*y-w*t| :=
    le_trans (by simpa only [mul_comm t δ] using (div_le_iff₀ hδ).mp ht₂) hw
  have hn : 2*(L*b^2)*(g*b) ≤ |t*y-w*t| := by
    apply le_trans _ hw
    rw [← he]
    unfold g
    field_simp
    exact le_rfl
  obtain ⟨E,hm,hB,hgood⟩ := D.safe_event (mul_pos ha hb) hc hr
  have hcost : t^4 * (P.prod Q).real E ≤ 2*sheetCost v C/g^12 := by
    rw [le_div_iff₀ (by positivity)]
    rw [← he]
    convert hB using 1
    ring
  exact resample_product hd D.output D.input hm hgood
    (D.safe_agree (by positivity) (by positivity) hx hn) (by positivity) hcost

variable {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    {ι : Type*} {α w : ι → ℝ} {Z : ι → Process Ω} {B : Process Ω'}

/-- A field with a diffuse fourth-cumulant signal cannot be realized
by countably many independent variational modes. -/
theorem Persistent.excludes_variational [Countable ι] {P : Pulse}
    (h : Persistent (P.signal (statistic ν B))) (hr : 0 < r)
    (hs : Summable fun i => α i ^ 2) (hz : ∀ i, VariationalMode μ (Z i) (w i) r) :
    ¬ IndependentSum μ Z α ν B :=
  h.no_independent_sum hr hs (fun i => (hz i).stationary) (fun i => (hz i).resamples)

theorem Persistent.excludes_finite [Fintype ι] {P : Pulse}
    (h : Persistent (P.signal (statistic ν B))) (hr : 0 < r)
    (hz : ∀ i, VariationalMode μ (Z i) (w i) r)
    (hi : ∀ t x : ℝ, 0 < t → iIndepFun (fun i => change (Z i) t x) μ) (α : ι → ℝ) :
    ¬ ∀ t x : ℝ, 0 < t → IdentDistrib (modeSum α Z t x univ) (B t x) μ ν :=
  h.no_finite_sum hr (fun i => (hz i).stationary) (fun i => (hz i).resamples) hi α

end Kpz.ModeExclusion
