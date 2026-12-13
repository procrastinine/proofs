module

public import Mbl.Nonresonance.RealSection
public import Mbl.Nonresonance.TraceRelations

/-!
# Energy identities obtained by analytic continuation

A finite chain of overlapping holomorphic charts represents one
continuation. Starting with a relation at random real fields, we
propagate it along every such chain. Transitivity on ordered pairs
then rules out all integer relations except linear combinations of
the traces of the sectors.
-/

@[expose] public section
noncomputable section

namespace Mbl.Nonresonance

open Finset


open MeasureTheory Filter Set Mbl.Probability
open scoped Topology ENNReal

/-- A local holomorphic labeling of a finite list of levels. -/
structure Branches (I ι : Type*) [Fintype I] where
  domain : Set (I → ℂ)
  isOpen : IsOpen domain
  connected : IsPreconnected domain
  level : ι → (I → ℂ) → ℂ
  analytic : ∀ i, AnalyticOnNhd ℂ (level i) domain

variable {I ι κ : Type*} [Fintype I]

namespace Branches

/-- The given labels agree on some nonempty open part of the overlap. -/
def Overlap (P Q : Branches I ι) : Prop :=
  ∃ z ∈ P.domain ∩ Q.domain, ∀ᶠ w in 𝓝 z, ∀ i, P.level i w = Q.level i w

/-- Each step is a direct analytic continuation on an overlap. -/
abbrev Continues (P Q : Branches I ι) : Prop := Relation.ReflTransGen Overlap P Q

/-- A loop need only return the selected values at the original point. -/
def Returns (P : Branches I ι) (z : I → ℂ) (σ : ι → ι) : Prop :=
  ∃ Q, P.Continues Q ∧ z ∈ Q.domain ∧ ∀ i, Q.level i z = P.level (σ i) z

variable [Fintype ι] {P Q : Branches I ι}

def test (P : Branches I ι) (c : ι → ℤ) (z : I → ℂ) : ℂ := ∑ i, (c i : ℂ) * P.level i z

theorem analytic_test (P : Branches I ι) (c : ι → ℤ) :
    AnalyticOnNhd ℂ (P.test c) P.domain := by
  let f := fun (i : ι) (z : I → ℂ) => (c i : ℂ) * P.level i z
  have h : AnalyticOnNhd ℂ (∑ i, f i) P.domain := by
    apply Finset.analyticOnNhd_sum
    exact fun i _ z hz => analyticAt_const.fun_mul (P.analytic i z hz)
  have he : P.test c = ∑ i, f i := by
    funext z
    simp only [test, Finset.sum_apply, f]
  exact he.symm ▸ h

theorem Overlap.identity (h : P.Overlap Q) {c : ι → ℤ} (hP : EqOn (P.test c) 0 P.domain) :
    EqOn (Q.test c) 0 Q.domain := by
  obtain ⟨z, ⟨hp, hq⟩, hw⟩ := h
  apply (Q.analytic_test c).eqOn_zero_of_preconnected_of_eventuallyEq_zero Q.connected hq
  filter_upwards [P.isOpen.mem_nhds hp, hw] with w hwp he
  refine Eq.trans ?_ (hP hwp)
  exact sum_congr rfl fun i _ => by rw [he]

theorem Continues.identity (h : P.Continues Q) {c : ι → ℤ} (hP : EqOn (P.test c) 0 P.domain) :
    EqOn (Q.test c) 0 Q.domain := by
  induction h with
  | refl => exact hP
  | tail _ h ih => exact h.identity ih

theorem Returns.identity {z : I → ℂ} {σ : ι → ι} (h : P.Returns z σ)
    {c : ι → ℤ} (hP : EqOn (P.test c) 0 P.domain) :
    ∑ i, (c i : ℂ) * P.level (σ i) z = 0 := by
  obtain ⟨Q, hc, hz, he⟩ := h
  refine Eq.trans ?_ (Continues.identity hc hP hz)
  exact sum_congr rfl fun i _ => by rw [he]

variable [DecidableEq I] {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ]
    {q : ℝ → ℝ≥0∞} {G : Type*} [Group G] [MulAction G ι] [Fintype G] {s : ι → κ}

/-- At almost every field in a chart, all integer relations hold on
every sheet accessible by continuation from that chart. -/
theorem relations (P : Branches I ι) (hμ : ∀ i, ConditionalBound μ i q) (hq : q 0 = 0) :
    ∀ᵐ x ∂μ, realFields x ∈ P.domain → ∀ c : ι → ℤ, P.test c (realFields x) = 0 →
      ∀ σ, P.Returns (realFields x) σ → ∑ i, (c i : ℂ) * P.level (σ i) (realFields x) = 0 := by
  have ha (c : ι → ℤ) := holomorphic_identity P.isOpen P.connected (P.analytic_test c) hμ hq
  filter_upwards [ae_all_iff.mpr ha] with x hx hxP c hc σ hσ
  exact hσ.identity (hx c hxP hc)

/-- The choice of the finite group may be tailored to the charge
sectors. No assumption of independent permutations of the sectors is
needed. -/
theorem traceRelations (P : Branches I ι)
    (hμ : ∀ i, ConditionalBound μ i q) (hq : q 0 = 0) (hg : Flexible G s) :
    ∀ᵐ x ∂μ, realFields x ∈ P.domain →
      (∀ g : G, P.Returns (realFields x) (fun i => g • i)) →
      ∀ E : ι → ℝ, (∀ i, P.level i (realFields x) = (E i : ℂ)) →
        SimpleWithin s E → TraceRelations s E := by
  filter_upwards [P.relations hμ hq] with x hx hxP hr E hE hs
  refine hg.traceRelations hs fun c hc g => ?_
  have hh : P.test c (realFields x) = 0 := by
    simp only [test, hE]
    exact_mod_cast hc
  have ht := hx hxP c hh _ (hr g)
  simp only [hE] at ht
  exact_mod_cast ht

/-- Local analytic continuations suffice for a global almost sure
statement on the real fields. -/
theorem traceRelations_of_local {E : (I → ℝ) → ι → ℝ}
    (hμ : ∀ i, ConditionalBound μ i q) (hq : q 0 = 0) (hg : Flexible G s)
    (hs : ∀ᵐ x ∂μ, SimpleWithin s (E x))
    (h : ∀ x, SimpleWithin s (E x) → ∃ P : Branches I ι,
      ∀ᶠ y in 𝓝 x, realFields y ∈ P.domain ∧
        (∀ g : G, P.Returns (realFields y) (fun i => g • i)) ∧
        (∀ i, P.level i (realFields y) = (E y i : ℂ))) :
    ∀ᵐ x ∂μ, TraceRelations s (E x) := by
  have ht : ∀ᵐ x ∂μ, x ∈ {z | SimpleWithin s (E z)} → TraceRelations s (E x) := by
    apply ae_of_local
    intro x hx
    obtain ⟨P, hp⟩ := h x hx
    refine ⟨_, hp, ?_⟩
    filter_upwards [P.traceRelations hμ hq hg, hs] with y hy hys hm
    exact hy hm.1 hm.2.1 (E y) hm.2.2 hys
  filter_upwards [hs, ht] with x hx htx
  exact htx hx

end Branches

end Mbl.Nonresonance
