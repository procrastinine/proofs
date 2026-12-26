import Kpz.ThermalCorrected.MarginExpansion
import Kpz.ThermalCorrected.MarkedResponse
import Kpz.ThermalCorrected.ClusterSeries

/-!
# Responses of groups of cells in a chain

The responses in the expansion of a finite chain are the ones estimated
from the unitary windows, both for a group of cells between two cuts and
for a marked group.
-/

noncomputable section

open Finset Kpz.ThermalState.Block

namespace Kpz.ThermalTransport.FiniteRow.SpinMoment

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Cartesian Rotation
open Kpz.Yangian.Corrected.Window Kpz.Yangian.Corrected.CellWord
open Matrix hiding row
open scoped Kronecker Matrix.Norms.L2Operator
open Kpz.ThermalState.Block Renewal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d n a e r m s p L : ℕ} [NeZero d] {S : Cartesian (One d)} {b u : ℝ}
  {η : Bond d} {β : ℝ} {M : Obs d 2}

lemma string_run {l : List (Cell m)} (h : a+Cell.total l ≤ n) :
    stringAt η β n a l = run η β n a (l.flatMap Cell.blocks) := by
  induction l generalizing a with
  | nil => exact (padL_one _ _ _ _).symm
  | cons x l ih =>
    rw [Cell.total_cons] at h
    have hs : span (Cell.blocks x) 0 = Cell.size x := rfl
    have ht : span (l.flatMap Cell.blocks) 0 = Cell.total l := by
      clear ih h
      induction l with
      | nil => rfl
      | cons y l ih => rw [List.flatMap_cons,span_append,span_eq,ih,Cell.total_cons]; rfl
    rw [List.flatMap_cons,run_append η β (by rw [span_append,span_eq,hs,ht]; omega),hs,
      ← ih (by omega)]
    rfl

lemma run_whole {js : List ℕ} (h : span js 0 = n) :
    run η β n 0 js = (chain η β js).atLength n := by
  have hl : (chain η β js).len = n := (chain_length ..).trans h
  subst hl
  rw [Segment.atLength,dite_eq_left rfl]
  exact padL_self _ _ _

lemma string_density {c : Cluster m} (h : Cluster.size c = n) :
    stringAt η β n 0 (c.1::c.2) = Cluster.density η β c n := by
  have ht : Cell.total (c.1::c.2) = n := h
  rw [string_run (by omega),run_whole]
  · rfl
  · rw [← chain_length η β]
    exact (Cluster.segment_size η β c).trans h

lemma string_margin {x : Margin m} (h : Margin.size x = n) :
    stringAt η β n 0 (Margin.cells x) = Margin.density η β x n := by
  have ht : Cell.total (Margin.cells x) = n := h
  rw [string_run (by omega),run_whole]
  · rfl
  · exact (Margin.span_blocks x).trans h

lemma group_zero {V : Steps (Joint (SymIdx 2 s) d n)} (i : ℕ) (t : List ℕ) :
    group V e 0 (i::t) = CellWord.component V e 0 i t (axis (spin s) _) := by
  rw [group,Nat.zero_add]

omit [NeZero d] in
lemma left_mean (A J : Obs d n) (Z : Joint (SymIdx 2 s) d n) :
    ntr (siteHom _ _ A * sided s J false Z) = ntr (A * (J * ptrA Z)) := by
  have h₁ := Matrix.mul_assoc (siteHom (SymIdx 2 s) _ A) (siteHom (SymIdx 2 s) _ J) Z
  have h₂ := site_average (A*J) Z
  rw [map_mul] at h₂
  exact (congrArg ntr h₁.symm).trans (h₂.trans (congrArg ntr (Matrix.mul_assoc A J _)))

omit [NeZero d] in
lemma ntr_turn {ι : Type} [Fintype ι] [DecidableEq ι] (X Y Z : Matrix ι ι ℂ) :
    ntr (X * (Z * Y)) = ntr ((Y * X) * Z) := by
  rw [← Matrix.mul_assoc,ntr_mul_comm,Matrix.mul_assoc]

omit [NeZero d] in
lemma right_mean (A J : Obs d n) (Z : Joint (SymIdx 2 s) d n) :
    ntr (siteHom _ _ A * sided s J true Z) = ntr (A * (ptrA Z * J)) := by
  have h₁ := ntr_turn (siteHom (SymIdx 2 s) _ A) (siteHom (SymIdx 2 s) _ J) Z
  have h₂ := site_average (J*A) Z
  rw [map_mul] at h₂
  exact h₁.trans (h₂.trans (ntr_turn A J (ptrA Z)).symm)

lemma symTest_eq {ι : Type} [Fintype ι] [DecidableEq ι] (A J X : Matrix ι ι ℂ) :
    symTest A J X = (ntr (A * (J * X)) + ntr (A * (X * J)))/2 := by
  rw [← ntr_add,← Matrix.mul_add,div_eq_inv_mul]
  rfl

omit [NeZero d] in
lemma mean_test (A J : Obs d n) (Z : Joint (SymIdx 2 s) d n) :
    (ntr (siteHom _ _ A * sided s J false Z) + ntr (siteHom _ _ A * sided s J true Z))/2 =
      symTest A J (ptrA Z) := by
  rw [left_mean,right_mean,symTest_eq]

variable {γ : Type} [Fintype γ] [DecidableEq γ] {P : Pattern S γ}
  (h : P.Passes r) (hw : ∀ c, P.width c ≤ r) (hR : Ready L (P.size L) b p s) (hu : |u| ≤ 1/2)

/-- The transfer of a group of cells is the response of its sweep. -/
theorem ratio_eq (c : Cluster m) : ratio η β (h.steps hw hR hu e) e c =
    Cluster.response η β (F:=fun n => P.family (n+1)) (A:=fun n => P.inside (n+1))
      (fun n => h.units hw hR (n+1)) hu e c := by
  have hn : Cluster.size c-1+1 = Cluster.size c := Nat.sub_add_cancel (Cluster.lower c)
  have hh (N : ℕ) (hN : N = Cluster.size c) : ratio η β (h.steps hw hR hu e) e c =
      SpinMoment.scalar (Cluster.density η β c N) s (CellWord.component (h.steps hw hR hu e N) e 0
        (Cell.size c.1) (c.2.map Cell.size) (axis (spin s) _)) := by
    subst hN
    rw [ratio,passage,Nat.zero_add,string_density rfl]
  exact hh _ hn

/-- The mean of the two marked terms is the marked response. -/
theorem marked_mean (x : Margin m) :
    (marked η β (h.steps hw hR hu e) e M false x + marked η β (h.steps hw hR hu e) e M true x)/2 =
      Margin.mark η β M (h.units hw hR (Margin.size x-1+1)) hu e x := by
  have hn : Margin.size x-1+1 = Margin.size x :=
    Nat.sub_add_cancel ((Nat.le_add_left 1 m).trans (Margin.lower x))
  have hh (N : ℕ) (hN : N = Margin.size x) (b : Bool) : marked η β (h.steps hw hR hu e) e M b x =
      ntr (siteHom _ _ (Margin.density η β x N) * sided s (padL d 0 N (Margin.site x) 2 M) b
        (group (h.steps hw hR hu e N) e 0 (Margin.widths x))) := by
    subst hN
    rw [marked,string_margin rfl]
  have hg (N : ℕ) : group (h.steps hw hR hu e N) e 0 (Margin.widths x) =
      CellWord.component (h.steps hw hR hu e N) e 0 (Cell.size (Margin.shape x).1)
        ((Margin.shape x).2.map Cell.size) (axis (spin s) _) :=
    (congrArg (group (h.steps hw hR hu e N) e 0) (Margin.shape_widths x).symm).trans
      (group_zero _ _)
  rw [hh _ hn,hh _ hn,mean_test,hg]
  exact rfl

end Kpz.ThermalTransport.FiniteRow.SpinMoment
