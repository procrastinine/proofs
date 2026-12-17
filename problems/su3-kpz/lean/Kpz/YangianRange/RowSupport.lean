import Kpz.YangianRange.Interval
import Kpz.ThermalState.Pair

/-!
# Interior support of iterated commutators

A commutator with an interaction of range m+1 needs at most m
additional sites on either side. Fixed endpoint terms disappear once
the support stays outside both end blocks.
-/

noncomputable section

open Fin.NatCast
open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.Setting
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Range.Row

variable {d L m k : ℕ} [NeZero d]

def Interior (k : ℕ) (X : Obs d L) : Prop := After k X ∧ Before (L-k) X

namespace Interior

variable {X Y : Obs d L}

omit [NeZero d] in
lemma weaken (hx : Interior k X) (hm : m ≤ k) : Interior m X :=
  ⟨hx.1.weaken hm, hx.2.weaken (by omega)⟩

omit [NeZero d] in
lemma zero : Interior k (0 : Obs d L) := ⟨Avoid.zero,Avoid.zero⟩

omit [NeZero d] in
lemma adjoint (hx : Interior k X) : Interior k Xᴴ := ⟨hx.1.adjoint, hx.2.adjoint⟩

omit [NeZero d] in
lemma local_spin (i : Fin L) (hi : k ≤ i.val) (hi' : i.val+k < L) (A : One d) :
    Interior k (loc i A) :=
  ⟨(loc_after i A).weaken hi, (loc_before i A).weaken (by omega)⟩

omit [NeZero d] in
lemma sub (hx : Interior k X) (hy : Interior k Y) : Interior k (X-Y) :=
  ⟨hx.1.sub hy.1, hx.2.sub hy.2⟩

omit [NeZero d] in
lemma mul (hx : Interior k X) (hy : Interior k Y) : Interior k (X*Y) :=
  ⟨hx.1.mul hy.1, hx.2.mul hy.2⟩

lemma grow (hx : Interior (k+m) X) (A : Obs d (m+1)) :
    Interior k (adM (interval A L) X) := by
  rw [interval, ad_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have ha (i : ℕ) : Interior k
      (padL d 0 L i (m+1) A * X - X * padL d 0 L i (m+1) A) := by
    by_cases h : i < k
    · rw [(commute_separate (pad_before A) (hx.1.weaken (by omega))).eq, sub_self]
      exact zero
    by_cases h' : L-k < i+(m+1)
    · rw [(commute_separate (hx.2.weaken (by omega)) (pad_after A)).eq, sub_self]
      exact zero
    have hy : Interior k (padL d 0 L i (m+1) A) :=
      ⟨(pad_after A).weaken (by omega), (pad_before A).weaken (by omega)⟩
    have hp := hx.weaken (show k ≤ k+m by omega)
    exact (hy.mul hp).sub (hp.mul hy)
  exact ⟨Avoid.sum _ _ fun i _ => (ha i).1, Avoid.sum _ _ fun i _ => (ha i).2⟩

lemma ignores (hx : Interior k X) {r : ℕ} (hr : r ≤ k)
    (U W : Obs d r) :
    Commute (padL d 0 L 0 r U + padL d 0 L (L-r) r W) X :=
  (commute_separate (pad_before U) (hx.1.weaken (by omega))).add_left
    (commute_separate (hx.2.weaken (by omega)) (pad_after W)).symm

end Interior

def LocalAction (r k : ℕ) (F : Obs d L) : Prop :=
  ∀ l, k ≤ l → ∀ X, Interior (l+r) X → Interior l (adM F X)

lemma action {F : ∀ L, Obs d L} {A : Obs d (m+1)}
    (h : Ends (fun L => F L - interval A L)) :
    ∃ k, ∀ᶠ L in atTop, LocalAction m k (F L) := by
  obtain ⟨k,U,W,h⟩ := h
  refine ⟨k, ?_⟩
  filter_upwards [h] with L he
  intro l hl X hx
  have hc := hx.ignores (show k ≤ l+m by omega) U W
  change F L - interval A L = _ at he
  rw [← he] at hc
  have he' : adM (F L) X = adM (interval A L) X := by
    have hv := hc.eq
    rw [sub_mul, mul_sub] at hv
    rw [ad_apply, ad_apply]
    rw [sub_eq_sub_iff_add_eq_add] at hv ⊢
    exact hv.trans (add_comm _ _)
  rw [he']
  exact hx.grow A

end Kpz.Yangian.Range.Row
