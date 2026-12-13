module

public import Mbl.Intervals.Inverse
public import Mbl.Intervals.LossTail

/-!
# Joint small values on an interval

The regions for a sublist may record different choices of cuts, pivot
coordinates and grid boxes. The inverse bound is only required within
each region, on pairs of samples that agree away from the selected
pivots. The resulting probability estimate is relative to the entire
exterior sigma algebra.
-/

@[expose] public section

noncomputable section

namespace Mbl.Intervals

open MeasureTheory Finset Mbl.Probability Function
open scoped ENNReal

open Mbl.Probability.Front

variable {I J : Type*} [DecidableEq I] {W : Set I} {P : Measure (I → ℝ)}
    {D : Set (I → ℝ)} {G : J → (I → ℝ) → ℝ} {K C L ρ β : ℝ}

/-- The information supplied by the field at a site. -/
abbrev field (i : I) : MeasurableSpace (I → ℝ) :=
  MeasurableSpace.comap (fun x => x i) inferInstance

omit [DecidableEq I] in
theorem field_le (i : I) : field i ≤ inferInstanceAs (MeasurableSpace (I → ℝ)) :=
  (measurable_pi_apply i).comap_le

/-- A measurable exterior observation cannot see a change at any
interior site. No assumption on the field law is used here. -/
theorem exterior {B : Set (I → ℝ)} (hB : MeasurableSet[localSpace field Wᶜ] B)
    {i : I} (hi : i ∈ W) (x : I → ℝ) (v : ℝ) :
    update x i v ∈ B ↔ x ∈ B := by
  let m : MeasurableSpace (I → ℝ) := {
    MeasurableSet' := fun A => update x i v ∈ A ↔ x ∈ A
    measurableSet_empty := Iff.rfl
    measurableSet_compl := fun _ h => not_congr h
    measurableSet_iUnion := fun f h => by
      simp only [Set.mem_iUnion]
      exact exists_congr h }
  have hle : localSpace field Wᶜ ≤ m := by
    apply iSup₂_le
    intro j hj A hA
    have hji : j ≠ i := fun he => hj (he ▸ hi)
    obtain ⟨S,_,rfl⟩ := hA
    change update x i v j ∈ S ↔ x j ∈ S
    rw [update_of_ne hji]
  exact hle B hB

namespace Pivots

/-- Every sublist admits its own finite cover. Its cost depends only
on the number of rows retained in the sublist. -/
def Covered (W : Set I) (D : Set (I → ℝ)) (G : J → (I → ℝ) → ℝ)
    (K C : ℝ) : Prop :=
  ∀ s : Finset J, ∃ regions : Finset (Set (I → ℝ)),
    D ⊆ ⋃ U ∈ regions, U ∧
    (regions.card : ℝ) ≤ Real.exp (C * s.card) ∧
    ∀ U ∈ regions, MeasurableSet U ∧ ∃ (π : J → I) (w : J → ℝ),
      Set.InjOn π s ∧ (∀ i ∈ s, π i ∈ W) ∧ (∀ i ∈ s, 0 < w i) ∧
        InverseOn π w G K s U

/-- One row of the joint estimate costs the number of choices times
the one-field concentration bound at diameter 2 K. This expression is
independent of the weights and the ambient volume. -/
theorem Covered.joint [Countable I] [Fintype J] [IsFiniteMeasure P]
    (h : Covered W D G K C) (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hμ : ∀ i ∈ W, ConditionalBound P i (powerLaw ρ β))
    (hG : ∀ i, Measurable (G i))
    (hL : Real.exp C * (ρ * (2*K)^β) ≤ Real.exp L) :
    Lists.Joint field P W D G β L := by
  intro s u hu
  obtain ⟨regions,hsub,hcount,hgood⟩ := h s
  let A := ⋂ i ∈ s, {x | |G i x| ≤ u i}
  let r := ρ * (2*K)^β
  have hr : 0 ≤ r := mul_nonneg hρ (Real.rpow_nonneg (by positivity) _)
  have hp : 0 ≤ ∏ i ∈ s, (u i)^β := prod_nonneg fun i hi =>
    Real.rpow_nonneg (hu i hi).1.le _
  have hupper (U : Set (I → ℝ)) (hU : U ∈ regions) :
      LocalUpper field P W (U ∩ A) (r^s.card * ∏ i ∈ s, (u i)^β) := by
    obtain ⟨hm,π,w,hi,hW,hw,hI⟩ := hgood U hU
    intro V hv
    exact hI.probability hi hw hK hρ (fun i his => hμ _ (hW i his))
      hm (fun i _ => hG i) (fun i his => (hu i his).1.le)
      (localSpace_le field_le _ _ hv) (fun i his x v => (exterior hv (hW i his) x v).mp)
  have hh := LocalUpper.union regions (fun _ => r^s.card * ∏ i ∈ s, (u i)^β) hupper
  refine (hh.restrict ?_).mono ?_
  · intro x hx
    obtain ⟨U,hU,hxU⟩ := Set.mem_iUnion₂.mp (hsub hx.1)
    exact Set.mem_iUnion₂.mpr ⟨U,hU,hxU,hx.2⟩
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hp
  refine (mul_le_mul_of_nonneg_right hcount (pow_nonneg hr _)).trans ?_
  rw [mul_comm C,mul_comm L,Real.exp_nat_mul,Real.exp_nat_mul,← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le hr) hL _

end Pivots

end Mbl.Intervals
