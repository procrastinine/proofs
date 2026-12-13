import Kpz.Profile.WaveExchange
import Kpz.Profile.WaveSutherland
import Kpz.Profile.WaveShiftLaw

/-!
# A common continuous model for the chain operators

On the centered tracial Hilbert space the translations, physical
evolution and all real rectangular rows are commuting unitaries.
The word expansion gives separability of the full Hilbert space,
which also ensures that countable coordinates suffice on the cyclic
space of a charge.
-/
noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Kpz.LaxFamily Scatter Scatter.RectangleModule

variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ}


theorem tracial_separable (d : ℕ) [NeZero d] :
    TopologicalSpace.SeparableSpace (Hs d) := by
  let S := Submodule.span ℂ (Set.range (ew (d := d)))
  have hs : TopologicalSpace.IsSeparable (S : Set (Hs d)) :=
    (Set.countable_range _).isSeparable.span
  have hu : closure (S : Set (Hs d)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro v
    have h := lp.hasSum_single (by simp) v
    apply mem_closure_of_tendsto h
    filter_upwards with t
    refine S.sum_mem fun w _ => ?_
    have he := S.smul_mem (v w : ℂ) (Submodule.subset_span (Set.mem_range_self w))
    simpa only [ew,← lp.single_smul,smul_eq_mul,mul_one] using he
  exact TopologicalSpace.isSeparable_univ_iff.mp
    (hu ▸ TopologicalSpace.isSeparable_closure.mpr hs)

def physicalOperators (S : Kpz.LaxFamily.Setting n d) (hS : IsDefiningSU S) :
    Set (Hs d →L[ℂ] Hs d) :=
  {T | T = ShL 1 ∨ (∃ t, T = U t) ∨ ∃ i u, T = rectangularRows S hS i u}

lemma rectangular_unitary (hS : IsDefiningSU S) (i : RowIndex d) (u : ℝ) :
    rectangularRows S hS i u ∈ unitary (Hs d →L[ℂ] Hs d) := by
  obtain ⟨α,_,_,_,G,_,h⟩ := rectangularRows_real S hS i
  rw [(h u).1]
  exact (h u).2.tracial

lemma rectangular_measurable (hS : IsDefiningSU S) (v : Hs d) :
    StronglyMeasurable (fun p : RowIndex d × ℝ => rectangularRows S hS p.1 p.2 v) := by
  have h := (rectangularRows_real S hS).measurable v
  have g := h.comp_measurable (show Measurable
    (fun p : RowIndex d × ℝ => ((p.1,true),p.2)) by fun_prop)
  simpa only [Function.comp_def,orientedRow,ite_true] using g

lemma physical_unitary (hS : IsDefiningSU S) :
    ∀ T ∈ physicalOperators S hS, T ∈ unitary (Hs d →L[ℂ] Hs d) := by
  rintro T (rfl | ⟨t,rfl⟩ | ⟨i,u,rfl⟩)
  · exact shift_unitary _
  · exact (swapBond d).U_unitary t
  exact rectangular_unitary hS i u

lemma physical_centered (hS : IsDefiningSU S) :
    ∀ T ∈ physicalOperators S hS, InvariantSpace H0 T ∧ InvariantSpace H0 (star T) := by
  rintro T (rfl | ⟨t,rfl⟩ | ⟨i,u,rfl⟩)
  · rw [shift_adjoint]
    exact ⟨fun _ hv => Fibre.Sh_mem_H0 _ hv,fun _ hv => Fibre.Sh_mem_H0 _ hv⟩
  · rw [ContinuousLinearMap.star_eq_adjoint,(swapBond d).adjoint_U]
    exact ⟨fun _ hv => (swapBond d).U_mem_H0 _ hv,fun _ hv => (swapBond d).U_mem_H0 _ hv⟩
  obtain ⟨α,_,_,_,G,_,h⟩ := rectangularRows_real S hS i
  rw [(h u).1]
  exact ⟨fun _ hv => (G u).Trow_mem_H0 hv,fun _ hv => (G u).TrowA_mem_H0 hv⟩

lemma physical_commute (hS : IsDefiningSU S) (hP : S.h = swapM) :
    ∀ T ∈ physicalOperators S hS, ∀ V ∈ physicalOperators S hS, Commute T V := by
  have hs (T) (h : T ∈ physicalOperators S hS) : Commute T (ShL 1) := by
    refine ContinuousLinearMap.ext (fun v => ?_)
    rcases h with rfl | ⟨t,rfl⟩ | ⟨i,u,rfl⟩
    · rfl
    · exact (swapBond d).shComm_U _ _ _
    obtain ⟨α,_,_,_,G,_,h⟩ := rectangularRows_real S hS i
    rw [(h u).1]
    exact (G u).Trow_Sh _ _
  have ht (t : ℝ) (T) (h : T ∈ physicalOperators S hS) : Commute T (U t) := by
    rcases h with rfl | ⟨u,rfl⟩ | ⟨i,u,rfl⟩
    · exact (hs _ (.inr (.inl ⟨t,rfl⟩))).symm
    · refine ContinuousLinearMap.ext fun v =>
        ((swapBond d).U_add u t v).symm.trans ?_
      rw [add_comm]
      exact (swapBond d).U_add t u v
    exact rectangular_time hS hP i u t
  intro T hT V hV
  rcases hT with rfl | ⟨t,rfl⟩ | ⟨i,u,rfl⟩
  · exact (hs _ hV).symm
  · exact (ht _ _ hV).symm
  rcases hV with rfl | ⟨t,rfl⟩ | ⟨j,v,rfl⟩
  · exact hs _ (.inr (.inr ⟨i,u,rfl⟩))
  · exact rectangular_time hS hP i u t
  exact rectangular_commute hS i j u v

end Kpz.Profile.Cut
