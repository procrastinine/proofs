module

public import Mbl.Probability.Concentration
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-!
# Algebraic exceptional sets for correlated random fields

Suppose the field at each site of a finite region has a conditionally
atomless law. A measurable function which is polynomial in each of
these fields cannot vanish with positive probability if one can make
it nonzero by changing those fields. The surrounding variables may
be infinite in number and their law need not have a density.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Finset Function MeasureTheory Mbl.Probability
open scoped ENNReal

namespace Generic

variable {I : Type*} [DecidableEq I] {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ]
    {q : ℝ → ℝ≥0∞} {S : Finset I} {F : (I → ℝ) → ℂ}

/-- Polynomial dependence when each site in a region is varied alone. -/
def OnLines (S : Finset I) (F : (I → ℝ) → ℂ) : Prop :=
  ∀ i ∈ S, ∀ x, ∃ p : Polynomial ℂ, ∀ t : ℝ, F (update x i t) = p.eval (t : ℂ)

omit [IsProbabilityMeasure μ] in
private lemma replace_measurable (i : I) (t : ℝ) :
    Measurable (fun x : I → ℝ => update x i t) := by
  apply Measurable.of_eval
  intro j
  by_cases hj : j = i
  · simp [hj]
  · simpa [hj] using measurable_pi_apply (X := fun _ : I => ℝ) j

/-- A typical zero persists under any one prescribed replacement.
A polynomial which becomes nonzero on that line has only finitely many roots. -/
lemma OnLines.replace (h : OnLines S F) (hF : Measurable F)
    {i : I} (hi : i ∈ S) (hμ : ConditionalBound μ i q) (hq : q 0 = 0) (t : ℝ) :
    ∀ᵐ x ∂μ, F x = 0 → F (update x i t) = 0 := by
  classical
  let E := {x | F x = 0} ∩ {x | F (update x i t) = 0}ᶜ
  have he : MeasurableSet E := (measurableSet_eq_fun hF measurable_const).inter
    (measurableSet_eq_fun (hF.comp (replace_measurable i t)) measurable_const).compl
  rw [ae_iff]
  simp only [not_imp]
  change μ E = 0
  apply le_zero_iff.mp
  refine hμ.section_bound he fun x ν hν => ?_
  have : NullSingletonClass ν := ⟨fun r => le_zero_iff.mp <|
    (hν.of_diameter (r := 0) le_rfl (E := {r}) (by simp)).trans_eq hq⟩
  obtain ⟨p, hp⟩ := h i hi x
  let R := (Complex.ofReal ⁻¹' (p.roots.toFinset : Set ℂ))
  have hr : R.Finite := p.roots.toFinset.finite_toSet.preimage Complex.ofReal_injective.injOn
  refine (measure_mono (t := R) ?_).trans_eq (hr.measure_zero ν)
  intro r hxr
  change F (update x i r) = 0 ∧ F (update (update x i r) i t) ≠ 0 at hxr
  rw [update_idem, hp, hp] at hxr
  have hn : p ≠ 0 := fun h0 => hxr.2 (by simp [h0])
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr hxr.1)

/-- A typical zero persists under *all* changes in the finite region.
The replacements may depend on the surrounding fields. Countably many
prescribed changes at each site suffice for polynomial interpolation. -/
theorem OnLines.ae_rigid (h : OnLines S F) (hF : Measurable F)
    (hμ : ∀ i ∈ S, ConditionalBound μ i q) (hq : q 0 = 0) :
    ∀ᵐ x ∂μ, F x = 0 → ∀ z, (∀ j ∉ S, z j = x j) → F z = 0 := by
  induction S using Finset.induction_on generalizing F with
  | empty =>
    exact Filter.Eventually.of_forall fun x hx z hz =>
      (show z = x from funext fun j => hz j (notMem_empty _)) ▸ hx
  | @insert i S hi ih =>
    have hm := hμ i (mem_insert_self _ _)
    have ha (n : ℕ) : ∀ᵐ x ∂μ, F x = 0 →
        ∀ z, (∀ j ∉ S, z j = x j) → F (update z i n) = 0 := by
      have hp : OnLines S (fun y => F (update y i n)) := by
        intro j hj y
        obtain ⟨p, hp⟩ := h j (mem_insert_of_mem hj) (update y i n)
        refine ⟨p, fun t => ?_⟩
        dsimp only
        rw [update_comm (show j ≠ i from ne_of_mem_of_not_mem hj hi), hp]
      have hr := ih hp (hF.comp (replace_measurable i n))
        (fun j hj => hμ j (mem_insert_of_mem hj))
      filter_upwards [h.replace hF (mem_insert_self _ _) hm hq n, hr] with x hx hxr
      exact fun hf => hxr (hx hf)
    filter_upwards [ae_all_iff.mpr ha] with x hx
    intro hf z hz
    obtain ⟨p, hp⟩ := h i (mem_insert_self _ _) z
    have he : p = 0 := by
      apply p.eq_zero_of_infinite_isRoot
      refine (Set.infinite_range_of_injective
        (Nat.cast_injective (R := ℂ))).mono ?_
      rintro _ ⟨n, rfl⟩
      have hn := hx n hf (update z i (x i)) (by
        intro j hj
        by_cases hji : j = i
        · simp [hji]
        · simpa [hji] using hz j (by simp [hji, hj]))
      rw [update_idem, hp, Complex.ofReal_natCast] at hn
      exact hn
    simpa [he] using hp (z i)

/-- Generic nonvanishing with an arbitrary random environment outside S. -/
theorem OnLines.ae_ne (h : OnLines S F) (hF : Measurable F)
    (hμ : ∀ i ∈ S, ConditionalBound μ i q) (hq : q 0 = 0)
    (hz : ∀ᵐ x ∂μ, ∃ z, (∀ j ∉ S, z j = x j) ∧ F z ≠ 0) :
    ∀ᵐ x ∂μ, F x ≠ 0 := by
  filter_upwards [h.ae_rigid hF hμ hq, hz] with x hx ⟨z, hzx, hn⟩
  exact fun hf => hn (hx hf z hzx)

end Generic

end Mbl.Localization
