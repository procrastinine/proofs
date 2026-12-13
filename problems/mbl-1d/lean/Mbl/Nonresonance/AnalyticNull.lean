module

public import Mbl.Localization.Sections
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Zero sets for fields with atomless conditional laws

The product need not have a density. Work on a closed ball in the
supremum norm. A zero persists almost surely when a coordinate is
set to a prescribed value in the ball. Evaluating at one nonzero
point suffices. Second countability gives the local identity theorem
at almost every field.
-/

@[expose] public section
noncomputable section

namespace Mbl.Nonresonance

open Finset


open Filter Function MeasureTheory Set Mbl.Probability Metric
open scoped Topology ENNReal

variable {I : Type*} [Fintype I] [DecidableEq I]
    {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ] {q : ℝ → ℝ≥0∞}
    {z y : I → ℝ} {r : ℝ} {F : (I → ℝ) → ℂ}

/-- Continuity on the box and analyticity of the one-variable slices. -/
structure BoxAnalytic (F : (I → ℝ) → ℂ) (z : I → ℝ) (r : ℝ) : Prop where
  cont : ContinuousOn F (closedBall z r)
  lines : ∀ x ∈ closedBall z r, ∀ i, AnalyticOnNhd ℝ (fun t => F (update x i t))
    (closedBall (z i) r)

private lemma update_mem {x : I → ℝ} {i : I} {t : ℝ} (hr : 0 ≤ r)
    (hx : x ∈ closedBall z r) (ht : t ∈ closedBall (z i) r) :
    update x i t ∈ closedBall z r := by
  rw [mem_closedBall, dist_pi_le_iff hr] at hx ⊢
  intro j
  by_cases hj : j = i
  · subst j
    simpa only [update_self] using (mem_closedBall.mp ht)
  simpa only [update_of_ne hj] using hx j

omit [DecidableEq I] in
private lemma coord_mem {x : I → ℝ} (hr : 0 ≤ r) (hx : x ∈ closedBall z r) (i : I) :
    x i ∈ closedBall (z i) r :=
  (dist_pi_le_iff hr).mp (mem_closedBall.mp hx) i

private lemma update_analytic (x : I → ℝ) (i : I) (t : ℝ) :
    AnalyticAt ℝ (fun u : ℝ => update x i u) t := by
  have hf : (fun u : ℝ => update x i u) =
      fun u : ℝ => update x i 0 + u • (Pi.single i (1 : ℝ) : I → ℝ) := by
    funext u j
    by_cases hj : j = i
    · simp [hj]
    simp [hj]
  rw [hf]
  exact analyticAt_const.fun_add (analyticAt_id.fun_smul analyticAt_const)

theorem BoxAnalytic.of_analytic (hr : 0 ≤ r)
    (h : AnalyticOnNhd ℝ F (closedBall z r)) : BoxAnalytic F z r := by
  refine ⟨h.continuousOn, fun x hx i t ht => ?_⟩
  exact (h _ (update_mem hr hx ht)).comp (update_analytic x i t)

private lemma BoxAnalytic.fix (hf : BoxAnalytic F z r) (hr : 0 ≤ r)
    (i : I) (hy : y ∈ closedBall z r) :
    BoxAnalytic (fun x => F (update x i (y i))) z r := by
  have hmem {x : I → ℝ} (hx : x ∈ closedBall z r) :=
    update_mem hr hx (coord_mem hr hy i)
  refine ⟨hf.cont.comp (continuous_id.update i continuous_const).continuousOn
    (fun _ hx => hmem hx), ?_⟩
  intro x hx j
  by_cases hj : j = i
  · subst j
    simp only [update_idem]
    exact fun _ _ => analyticAt_const
  simp only [update_comm hj]
  exact hf.lines _ (hmem hx) j

private lemma BoxAnalytic.replace (hf : BoxAnalytic F z r) (hr : 0 ≤ r)
    (i : I) (hy : y ∈ closedBall z r) (hμ : ConditionalBound μ i q) (hq : q 0 = 0) :
    ∀ᵐ x ∂μ, x ∈ closedBall z r → F x = 0 → F (update x i (y i)) = 0 := by
  let E := {x | x ∈ closedBall z r ∧ F x = 0 ∧ F (update x i (y i)) ≠ 0}
  have hm : MeasurableSet E := by
    have h₁ := (hf.cont.preimage_isClosed_of_isClosed isClosed_closedBall
      (isClosed_singleton (x := (0 : ℂ)))).measurableSet
    have h₂ := ((hf.fix hr i hy).cont.preimage_isClosed_of_isClosed isClosed_closedBall
      (isClosed_singleton (x := (0 : ℂ)))).measurableSet
    convert h₁.diff h₂ using 1
    ext x
    simp only [E, mem_ofPred_eq, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    tauto
  rw [ae_iff]
  simp only [not_imp]
  change μ E = 0
  apply le_zero_iff.mp
  refine hμ.section_bound hm fun x ν hν => ?_
  have : NullSingletonClass ν := ⟨fun t => le_zero_iff.mp <|
    (hν.of_diameter (r := 0) le_rfl (E := {t}) (by simp)).trans_eq hq⟩
  by_cases hn : (update x i ⁻¹' E).Nonempty
  · obtain ⟨t, ht, _, ht'⟩ := hn
    have ha := hf.lines _ ht i
    simp only [update_idem] at ha ht'
    rcases ha.eqOn_zero_or_eventually_ne_zero_of_preconnected
      (convex_closedBall _ _).isPreconnected with h0 | he
    · exact (ht' (h0 (coord_mem hr hy i))).elim
    have hfin := (isCompact_closedBall (z i) r).finite_sdiff_of_mem_codiscreteWithin he
    refine (measure_mono ?_).trans_eq (hfin.measure_zero ν)
    intro u hu
    obtain ⟨hu, h0, _⟩ := hu
    exact ⟨by simpa only [update_self] using coord_mem hr hu i, fun h => h h0⟩
  rw [not_nonempty_iff_eq_empty.mp hn, measure_empty]

private lemma BoxAnalytic.replace_all (hf : BoxAnalytic F z r) (hr : 0 ≤ r)
    (S : Finset I) (hy : y ∈ closedBall z r)
    (hμ : ∀ i, ConditionalBound μ i q) (hq : q 0 = 0) :
    ∀ᵐ x ∂μ, x ∈ closedBall z r → F x = 0 → F (S.piecewise y x) = 0 := by
  induction S using Finset.induction_on generalizing F with
  | empty =>
    exact Eventually.of_forall fun x _ hx => by simpa using hx
  | @insert i S hi ih =>
    filter_upwards [hf.replace hr i hy (hμ i) hq, ih (hf.fix hr i hy)] with x hx hall
    intro hmem h0
    have hy' := hall hmem (hx hmem h0)
    have hid : (insert i S).piecewise y x = update (S.piecewise y x) i (y i) := by
      funext j
      by_cases h : j = i
      · simp [h]
      simp [h, Finset.piecewise]
    rw [hid]
    exact hy'

/-- A single nonzero witness in the box rules out zeros almost surely. -/
theorem BoxAnalytic.ae_ne (hf : BoxAnalytic F z r) (hr : 0 ≤ r)
    (hy : y ∈ closedBall z r) (hny : F y ≠ 0)
    (hμ : ∀ i, ConditionalBound μ i q) (hq : q 0 = 0) :
    ∀ᵐ x ∂μ, x ∈ closedBall z r → F x ≠ 0 := by
  filter_upwards [hf.replace_all hr univ hy hμ hq] with x hx
  intro hmem h0
  exact hny (by simpa using hx hmem h0)

omit [DecidableEq I] [IsProbabilityMeasure μ] in
/-- Local almost-sure statements on neighborhoods can be combined over
an arbitrary set in the field space. -/
theorem ae_of_local {S : Set (I → ℝ)} {p : (I → ℝ) → Prop}
    (h : ∀ x ∈ S, ∃ U ∈ 𝓝 x, ∀ᵐ y ∂μ, y ∈ U → p y) :
    ∀ᵐ y ∂μ, y ∈ S → p y := by
  classical
  choose! U hU hp using h
  obtain ⟨T, hsub, hT, hc⟩ :=
    TopologicalSpace.countable_cover_nhdsWithin (s := S) (f := U)
      (fun x hx => mem_nhdsWithin_of_mem_nhds (hU x hx))
  have ha : ∀ᵐ y ∂μ, ∀ x ∈ T, y ∈ U x → p y :=
    (ae_ball_iff hT).mpr fun x hx => hp x (hsub hx)
  filter_upwards [ha] with y hy hys
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp (hc hys)
  exact hy x hx hyx

/-- At a typical zero the function vanishes on a neighborhood.
This also applies when only one-variable slices are analytic. -/
theorem box_identity {S : Set (I → ℝ)}
    (h : ∀ x ∈ S, ∃ r, 0 < r ∧ BoxAnalytic F x r)
    (hμ : ∀ i, ConditionalBound μ i q) (hq : q 0 = 0) :
    ∀ᵐ x ∂μ, x ∈ S → F x = 0 → F =ᶠ[𝓝 x] 0 := by
  apply ae_of_local
  intro x hx
  obtain ⟨r, hr, ha⟩ := h x hx
  refine ⟨ball x r, ball_mem_nhds _ hr, ?_⟩
  by_cases hh : ∃ y ∈ closedBall x r, F y ≠ 0
  · obtain ⟨y, hy, hn⟩ := hh
    filter_upwards [ha.ae_ne hr.le hy hn hμ hq] with u hu hum hu0
    exact (hu (ball_subset_closedBall hum) hu0).elim
  push Not at hh
  refine Eventually.of_forall fun u hu _ => ?_
  filter_upwards [isOpen_ball.mem_nhds hu] with v hv
  exact hh v (ball_subset_closedBall hv)

/-- In particular, a real analytic function with no open set of
zeros has a null zero set for every conditionally atomless law. -/
theorem analytic_identity {S : Set (I → ℝ)}
    (hs : IsOpen S) (ha : AnalyticOnNhd ℝ F S)
    (hμ : ∀ i, ConditionalBound μ i q) (hq : q 0 = 0) :
    ∀ᵐ x ∂μ, x ∈ S → F x = 0 → F =ᶠ[𝓝 x] 0 := by
  refine box_identity (S := S) ?_ hμ hq
  intro x hx
  obtain ⟨r, hr, hb⟩ := nhds_basis_closedBall.mem_iff.mp (hs.mem_nhds hx)
  exact ⟨r, hr, .of_analytic hr.le (ha.mono hb)⟩

end Mbl.Nonresonance

