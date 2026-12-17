import Kpz.ThermalPressure.Atom

/-!
# The phase sum at a spectral label
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open Kpz.Yangian.Thermodynamic
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell Kpz.ThermalState.Fusion

variable {J I : Type*} [Fintype J] [Fintype I] {C : Coordinates J I}
    {k D : ℕ} {i : RowIndex k} {w : ℂ}

/-- A bound on path lengths and on the distance of every used edge
from the rectangular width. -/
structure Depth (C : Coordinates J I) (i : RowIndex k) (D : ℕ) : Prop where
  length : ∀ j, ∑ a, C.pos j a ≤ D
  shift : ∀ j a, ∀ n < C.pos j a, |C.diff a n + width i| ≤ D

def phaseSum (C : Coordinates J I) (j : J) (w : ℂ) :=
  ∑ a, ∑ n ∈ Finset.range (C.pos j a), atomRate (gapIndex C a n) w

def offsetValue (C : Coordinates J I) := C.base + ∑ a, C.axis a 0

variable (h : Phases C)
include h

omit [Fintype J] in
lemma Depth.close (hp : Depth C i D) (j : J) (a : I)
    {n : ℕ} (hn : n ∈ Finset.range (C.pos j a)) :
    CloseGap i (gapIndex C a n) D := by
  obtain ⟨hk,he⟩ := h.gap j a n (Finset.mem_range.mp hn)
  refine ⟨hk,?_⟩
  have hh := hp.shift j a n (Finset.mem_range.mp hn)
  rw [he,width,neg_add_eq_sub,abs_sub_comm] at hh
  exact_mod_cast hh

omit [Fintype J] in
lemma phaseSum_analytic (j : J) (hw : Jet.Strip.inside w) :
    AnalyticAt ℂ (phaseSum C j) w := by
  unfold phaseSum
  exact Finset.analyticAt_fun_sum _ fun a _ => Finset.analyticAt_fun_sum _ fun n hn =>
    atom_regular (h.gap _ _ _ (Finset.mem_range.mp hn)).1 hw

def GapFree (C : Coordinates J I) (w : ℂ) :=
  ∀ j a, ∀ n ∈ Finset.range (C.pos j a), poleProduct (gapIndex C a n) w ≠ 0

omit [Fintype J] in
lemma Depth.free (hp : Depth C i D) (hw : cone i.2 w) (hs : 2*(D:ℝ) ≤ scale i w) :
    GapFree C w :=
  fun j a _ hn => (hp.close h j a hn).free hw hs

omit h [Fintype J] in
lemma GapFree.analytic (hw : GapFree C w) (j : J) :
    AnalyticAt ℂ (phaseSum C j) w := by
  unfold phaseSum
  exact Finset.analyticAt_fun_sum _ fun a _ => Finset.analyticAt_fun_sum _ fun n hn =>
    pole_regular (hw j a n hn)

omit h [Fintype J] in
lemma phaseSum_jet (j : J) (hw : GapFree C w) (l : ℕ) :
    iteratedDeriv l (phaseSum C j) w =
    ∑ a, ∑ n ∈ Finset.range (C.pos j a), iteratedDeriv l (atomRate (gapIndex C a n)) w := by
  have ha (a : I) (n : ℕ) (hn : n ∈ Finset.range (C.pos j a)) :=
    pole_regular (hw j a n hn)
  unfold phaseSum
  rw [iteratedDeriv_fun_sum]
  · exact Finset.sum_congr rfl fun a _ =>
      iteratedDeriv_fun_sum (fun n hn => (ha a n hn).contDiffAt)
  · intro a _
    exact (Finset.analyticAt_fun_sum _ (ha a)).contDiffAt

omit [Fintype J] in
lemma gap_total (j : J) :
    ∑ a, ∑ n ∈ Finset.range (C.pos j a), (gapIndex C a n:ℝ) =
      offsetValue C - C.value j := by
  rw [offsetValue,Coordinates.value,add_sub_add_left_eq_sub,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc
    _ = ∑ n ∈ Finset.range (C.pos j a), (C.axis a n - C.axis a (n+1)) := by
      apply Finset.sum_congr rfl
      intro n hn
      have hx := (h.gap j a n (Finset.mem_range.mp hn)).2
      rw [Coordinates.diff] at hx
      linarith
    _ = _ := Finset.sum_range_sub' (C.axis a) _

omit [Fintype J] in
lemma sum_loss (j : J) (hw : GapFree C w) (l : ℕ) (i : RowIndex k) :
    iteratedDeriv l (phaseSum C j) w -
      (if l=0 then ((offsetValue C - C.value j:ℝ):ℂ) / quadratic i w else 0) =
      ∑ a, ∑ n ∈ Finset.range (C.pos j a), loss i (gapIndex C a n) l w := by
  rw [phaseSum_jet j hw,←gap_total h j]
  simp only [loss,Finset.sum_sub_distrib]
  split <;> simp [*,Finset.sum_div]

end Kpz.ThermalPressure
