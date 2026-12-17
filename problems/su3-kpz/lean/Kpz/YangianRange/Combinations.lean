import Kpz.YangianRange.FreeTest

/-!
# Conservation and the ordered test for general finite combinations

Fixed end terms do not change commutation with the bulk Hamiltonian.
When they are invariant, the commutator with the ordered spin remains
a sum of separate fixed end terms. These facts allow both tests to be
applied directly to a representative of a finite combination of flows.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

open Kpz.ThermalHierarchy Periodic

variable {F P S : ∀ L, Obs d L} {D : ∀ n, Obs d (n+2)} {h : Obs d 2}

lemma Ends.sum {ι : Type*} (s : Finset ι) (X : ι → ∀ L, Obs d L) (hx : ∀ i ∈ s, Ends (X i)) :
    Ends (fun L => ∑ i ∈ s, X i L) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (Ends.zero (d:=d))
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hx i (mem_insert_self i s)).add (ih fun j hj => hx j (mem_insert_of_mem hj))

lemma Ends.ordered (he : Ends F) (hi : ∀ᶠ L in atTop, SpinInvariant V (F L))
    (v : Fin N → ℝ) : Ends (fun L => adM (F L) (Yangian.ordered V (V.act v) L)) := by
  have hr : Represents V (0:Obs d 1) F := by
    refine ⟨fun _ => Commute.zero_left _,hi,he.congr ?_⟩
    exact Eventually.of_forall fun _ => by rw [interval_zero,sub_zero]
  apply (hr.ordered_ends v).congr
  exact Eventually.of_forall fun L => by
    rw [ad_apply (0:Obs d 1),Matrix.zero_mul,Matrix.mul_zero,sub_zero,interval_zero,sub_zero]

lemma Ends.interval_commutes (he : Ends F) (A : Obs d (m+1)) :
    InteriorCommutes F (interval A) := by
  obtain ⟨k,U,W,hk⟩ := he
  refine ⟨k+m,?_⟩
  filter_upwards [hk] with L hL i hi hi' X
  have ht := Row.Interior.local_spin i hi hi' X
  have ha := (ht.grow A).ignores le_rfl U W
  have hb := ht.ignores (by omega) U W
  rw [hL,commute_iff_eq,← sub_eq_zero,← ad_apply,Row.jacobi,ad_eq_zero ha.eq,
    ad_eq_zero hb.eq,map_zero,sub_zero]

omit [NeZero d] in
lemma InteriorCommutes.add (hf : InteriorCommutes F P) (hg : InteriorCommutes S P) :
    InteriorCommutes (fun L => F L + S L) P := by
  have hd := hf.subtract hg (-1)
  simpa only [neg_smul,one_smul,sub_neg_eq_add] using hd

omit [NeZero d] in
lemma InteriorCommutes.smul (hf : InteriorCommutes F P) (c : ℂ) :
    InteriorCommutes (fun L => c • F L) P := by
  obtain ⟨k,hk⟩ := hf
  refine ⟨k,?_⟩
  filter_upwards [hk] with L hL i hi hi' X
  rw [ad_apply,Matrix.smul_mul,Matrix.mul_smul,← smul_sub]
  exact (hL i hi hi' X).smul_left _

omit [NeZero d] in
lemma InteriorCommutes.sum {ι : Type*} (s : Finset ι) (X : ι → ∀ L, Obs d L)
    (hx : ∀ i ∈ s, InteriorCommutes (X i) P) : InteriorCommutes (fun L => ∑ i ∈ s, X i L) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0,Eventually.of_forall fun L i _ _ Q => ?_⟩
    simp only [sum_empty,ad_apply,Matrix.zero_mul,Matrix.mul_zero,sub_zero]
    exact Commute.zero_left _
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hx i (mem_insert_self i s)).add (ih fun j hj => hx j (mem_insert_of_mem hj))

theorem combination_commutes (hc : ∀ n, InteriorCommutes (interval (D n)) (interval h))
    (c : Flows) : InteriorCommutes (fun L => combination D L c) (interval h) := by
  simp only [combination_sum,← Complex.coe_smul]
  exact InteriorCommutes.sum _ (fun n L => (c n:ℂ) • interval (traceFree (D n)) L)
    (fun n _ => (hc n).traceFree.smul _)

theorem combination_spin (hi : ∀ n, SpinInvariant V (D n)) (L : ℕ) (c : Flows) :
    SpinInvariant V (combination D L c) := by
  intro a
  rw [combination_sum]
  exact Commute.sum_left _ _ _ fun n _ =>
    (interval_invariant (traceFree_spin (hi n)) L a).smul_left _

lemma traceFree_ad (A : Obs d (m+1)) (Y : Obs d L) :
    adM (interval (traceFree A) L) Y = adM (interval A L) Y := by
  rw [traceFree_interval,ad_apply,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,sub_sub_sub_cancel_right]
  rfl

theorem combination_ordered (Q : RationalSquare V) (c : Flows) (v : Fin N → ℝ) :
    Ends (fun L => adM (combination (Density Q) L c) (ordered V (V.act v) L)) := by
  let X := fun n (L : ℕ) => (c n:ℂ) • adM (interval (Density Q n) L) (ordered V (V.act v) L)
  apply (Ends.sum c.support X (fun n _ => (Density.ordered_ends Q n v).smul (c n))).congr
  refine Eventually.of_forall fun L => ?_
  rw [combination_sum,ad_apply,Finset.sum_mul,Finset.mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  rw [← Complex.coe_smul,Matrix.smul_mul,Matrix.mul_smul,← smul_sub,← ad_apply,traceFree_ad]

theorem Ends.combination_test {Q : RationalSquare V} {c : Flows}
    (he : Ends (fun L => F L - combination (Density Q) L c))
    (hi : ∀ᶠ L in atTop, SpinInvariant V (F L)) (v : Fin N → ℝ) :
    PairTest V F v := by
  have hx : ∀ᶠ L in atTop, SpinInvariant V (F L - combination (Density Q) L c) := by
    filter_upwards [hi] with L hl a
    exact (hl a).sub_left (combination_spin (Density.invariant Q) L c a)
  apply Ends.small
  apply ((he.ordered hx v).add (combination_ordered Q c v)).congr
  refine Eventually.of_forall fun L => ?_
  rw [ad_apply,ad_apply,ad_apply,Matrix.sub_mul,Matrix.mul_sub]
  abel

end Kpz.Yangian.Range
