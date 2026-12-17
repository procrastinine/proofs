import Kpz.YangianRange.DistantTrace

/-!
# Locality for a translation sum with separate endpoints

Each summand can enlarge either end of a support by at most its
own width. The same bound therefore applies to an open sum after
any fixed modification at its two ends.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

def Reach (k : ℕ) (F : Obs d L) : Prop :=
  (∀ {p : ℕ} {X : Obs d L}, Before p X → Before (p+k) (adM F X)) ∧
  (∀ {p : ℕ} {X : Obs d L}, After (p+k) X → After p (adM F X))

namespace Reach

variable {k p : ℕ} {F H X : Obs d L}

omit [NeZero d] in
lemma before (hf : Reach k F) (hx : Before p X) : Before (p+k) (adM F X) := hf.1 hx

omit [NeZero d] in
lemma after (hf : Reach k F) (hx : After (p+k) X) : After p (adM F X) := hf.2 hx

omit [NeZero d] in
lemma add (hf : Reach k F) (hh : Reach k H) : Reach k (F+H) := by
  have eq (X : Obs d L) : adM (F+H) X = adM F X + adM H X := by
    rw [ad_apply,ad_apply,ad_apply,Matrix.add_mul,Matrix.mul_add]; abel
  constructor
  · intro p X hx
    rw [eq]
    exact (hf.before hx).add (hh.before hx)
  intro p X hx
  rw [eq]
  exact (hf.after hx).add (hh.after hx)

lemma pad (h : m ≤ k) (o L : ℕ) (U : Obs d m) : Reach k (padL d 0 L o m U) := by
  constructor
  · intro p X hx
    by_cases ho : p ≤ o
    · rw [ad_eq_zero (commute_separate (hx.weaken ho) (pad_after U)).symm.eq]
      exact Avoid.zero
    have hx' := hx.weaken (q:=p+k) (by omega)
    have hu := (pad_before (o:=o) (n:=L) U).weaken (q:=p+k) (by omega)
    rw [ad_apply]
    exact (hu.mul hx').sub (hx'.mul hu)
  intro p X hx
  by_cases ho : o+m ≤ p+k
  · rw [ad_eq_zero (commute_separate ((pad_before U).weaken ho) hx).eq]
    exact Avoid.zero
  have hx' := hx.weaken (q:=p) (by omega)
  have hu := (pad_after (o:=o) (n:=L) U).weaken (q:=p) (by omega)
  rw [ad_apply]
  exact (hu.mul hx').sub (hx'.mul hu)

lemma bulk (h : m+1 ≤ k) (A : Obs d (m+1)) (L : ℕ) : Reach k (interval A L) := by
  unfold interval
  induction range (L-m) using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact ⟨fun {_} {_} _ => by rw [ad_skew,map_zero,neg_zero]; exact Avoid.zero,
      fun {_} {_} _ => by rw [ad_skew,map_zero,neg_zero]; exact Avoid.zero⟩
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (pad h i L A).add ih

end Reach

theorem Ends.reach {F : ∀ L, Obs d L} {A : Obs d (m+1)}
    (he : Ends (fun L => F L - interval A L)) : ∃ k : ℕ, ∀ᶠ L in atTop, Reach k (F L) := by
  obtain ⟨r,U,W,h⟩ := he
  refine ⟨r+(m+1),?_⟩
  filter_upwards [h] with L hL
  rw [sub_eq_iff_eq_add.mp hL]
  exact ((Reach.pad (by omega) _ _ U).add (Reach.pad (by omega) _ _ W)).add
    (Reach.bulk (by omega) A L)

end Kpz.Yangian.Range
