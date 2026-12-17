import Kpz.ModeExclusion.PulsePassage
import Kpz.Profile.WavePairContinuous

/-!
# Measurability of the sampled spin cut
-/
noncomputable section

open Matrix Finset Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre
open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.LaxFamily
open scoped InnerProductSpace

namespace Kpz.ModeExclusion.Quantum

variable {n d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d}
  {T U : Hs d →L[ℂ] Hs d} {A B : Fin n → Hs d}
open MeasureTheory
open Kpz.ModeExclusion.Poisson
open scoped NNReal
variable {X : Type} [MeasurableSpace X] {F : Collection X S}

lemma oriented_measurable (hS : IsDefiningSU S) (k : Fin n) :
    StronglyMeasurable (fun p : (RowIndex d × Bool) × ℝ =>
      orientedCut hS p.1 p.2 k) := by
  apply stronglyMeasurable_uncurry_of_countable
    (u := fun i v => orientedCut hS i v k)
  rintro ⟨i,_|_⟩
  all_goals
    let R := exteriorRectangle (row_height i) (i.2+1)
    have hc := R.continuous_realGate S hS (row_height i) (Nat.succ_pos _)
    have hb := measurable_cut hc (R.action (S.V.T k))
  · exact (measurable_action
      (A := fun u => (R.realGate S hS (row_height i) (Nat.succ_pos _) u).TrowA)
      (g:=id) (fun y => (stronglyMeasurable_rows hc y).2) measurable_id hb).neg
  · exact hb

namespace Collection

structure MeasurableFields (F : Collection X S) : Prop where
  row : ∀ y, StronglyMeasurable (fun x => F.row x y)
  cut : ∀ i, StronglyMeasurable (fun x => F.cut x i)

theorem measurable_selected (hS : IsDefiningSU S)
    {ι : X → RowIndex d × Bool} {v : X → ℝ} {active : Set X}
    (hi : Measurable ι) (hv : Measurable v) (ha : MeasurableSet active) :
    (selected hS ι v active).MeasurableFields := by
  classical
  refine ⟨fun y => ?_,fun k => ?_⟩
  · have h := ((rectangularRows_real S hS).measurable y).comp_measurable (hi.prodMk hv)
    have hu := @StronglyMeasurable.piecewise _ _ _ _ _ _ active (fun _ => Classical.propDecidable _) ha h (stronglyMeasurable_const (b:=y))
    convert hu using 1
    funext x
    by_cases hx : x ∈ active <;> simp [selected,hx,Set.piecewise]
  · have h := (oriented_measurable hS k).comp_measurable (hi.prodMk hv)
    have hu := @StronglyMeasurable.piecewise _ _ _ _ _ _ active (fun _ => Classical.propDecidable _) ha h (stronglyMeasurable_const (b:=(0:Hs d)))
    convert hu using 1
    funext x
    by_cases hx : x ∈ active <;> simp [selected,hx,Set.piecewise]

namespace MeasurableFields

variable (h : F.MeasurableFields)
include h

lemma action (y : Hs d) (m : ℕ) :
    StronglyMeasurable (fun v => F.transform (rows m v) y) := by
  induction m with
  | zero =>
    simp only [rows,List.ofFn_zero,transform_empty,one_apply_eq_self]
    exact stronglyMeasurable_const
  | succ m ih =>
    let tail (v : ℕ → X) := fun i => v (i+1)
    have ht : Measurable tail := by unfold tail; fun_prop
    have hu := measurable_action h.row (measurable_pi_apply 0) (ih.comp_measurable ht)
    have e (v : ℕ → X) : rows (m+1) v = [v 0] ++ rows m (tail v) := by
      rw [rows,List.ofFn_succ]
      rfl
    simp_rw [e,transform_append,transform_single]
    exact hu

lemma cut_at (i : Fin n) (m : ℕ) :
    StronglyMeasurable (fun v => F.spin (rows m v) i) := by
  induction m with
  | zero =>
    simp only [rows,List.ofFn_zero,spin_empty,Pi.zero_apply]
    exact stronglyMeasurable_const
  | succ m ih =>
    let tail (v : ℕ → X) := fun i => v (i+1)
    have ht : Measurable tail := by unfold tail; fun_prop
    have hu := measurable_action h.row (measurable_pi_apply 0) (ih.comp_measurable ht)
    have e (v : ℕ → X) : rows (m+1) v = [v 0] ++ rows m (tail v) := by
      rw [rows,List.ofFn_succ]
      rfl
    simp_rw [e,spin_append,spin_single,transform_single]
    exact ((h.cut i).comp_measurable (measurable_pi_apply 0)).add hu

end MeasurableFields

end Collection

end Kpz.ModeExclusion.Quantum
