import Kpz.ThermalCorrected.SpinWindow

/-!
# End support and physical spin balance in a finite chain
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {d n N r : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {η : Bond d} {B β t v C ρ : ℝ}

open Kpz.ThermalCurrent Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Window Weighted
open Kpz.Yangian.Corrected.Cartesian

variable {ω : Type} {l j m w s p L e : ℕ} {K D x b : ℝ} {S : Cartesian (One d)}
  {F : Family ω (Obs d (n+1))} {A : Finset ω}


open Kpz.Yangian.Corrected.Symmetric
variable [DecidableEq ω]

omit [NeZero d] [DecidableEq ω] in
lemma RealSpins.local_rows (h : RealSpins S F A) (ht : F.Tested A r)
    (U : F.Intervals A L K p s) (hx : |x| ≤ 1/2) :
    IntervalLocal (U.realRows hx) := by
  intro a b _ y hy i k
  exact (U.passive ht (h.away y hy i k) (x:=x) (by simpa using hx)).symm.eq

omit [NeZero d] in
lemma RealSpins.entrance (h : RealSpins S F A) (ht : F.Tested A r)
    (p s w : ℕ) (x : ℂ) (i : ω) :
    InBall (endSite false n) (2*w) (F.entrance A p s w 0 x i) := by
  intro y hy a k
  simp only [offset,endSite,Bool.false_eq_true,ite_false] at hy
  have he := h.away (l:=0) (j:=0+w) y (by omega) a k
  exact ((ht.end_passive he (by omega) p s x).entrance i).symm.eq

omit [NeZero d] in
lemma RealSpins.exitTerm (h : RealSpins S F A) (ht : F.Tested A r)
    (p s w : ℕ) (x : ℂ) (i : ω) :
    InBall (endSite true n) (2*w) (F.exitTerm A p s w (n+1) x i) := by
  intro y hy a k
  simp only [offset,endSite,ite_true,Fin.val_last] at hy
  have he := h.away (l:=n+1-w) (j:=n+1) y (by omega) a k
  exact ((ht.end_passive he (by omega) p s x).exitTerm i).symm.eq

omit [NeZero d] in
lemma RealSpins.exchange (h : RealSpins S F A) (ht : F.Tested A r)
    (p s : ℕ) (x : ℂ) (i : ω) (hw : w ≤ n+1) (a : Fin 3) :
    Commute (F.entrance A p s w 0 x i)
      (auxHom _ _ (Symmetric.spin s a) +
        siteHom (SymIdx 2 s) _ (∑ j : Fin (n+1), loc j (S a))) := by
  have he := ((ht.end_rotates (m:=0) (n:=0+w) (by omega) p s x a).entrance i).symm
  have hc : Commute (F.entrance A p s w 0 x i)
      (siteHom (SymIdx 2 s) _ (Q F.S (0+w) (n+1) a)) := by
    rw [Q,Finset.sum_apply,map_sum]
    apply Commute.sum_right
    intro j hj
    have hj' := spin_away (F:=F) (A:=A) (l:=0) (j:=0+w) (i:=j)
      (.inr (mem_Ico.mp hj).1) a
    exact ((ht.end_passive hj' (by omega) p s x).entrance i).symm
  have heq : Q F.S 0 (n+1) = Q F.S 0 (0+w) + Q F.S (0+w) (n+1) :=
    (sum_Ico_consecutive F.S (by omega : 0 ≤ 0+w) (by omega : 0+w ≤ n+1)).symm
  rw [← h.sum,heq,Pi.add_apply,map_add,← add_assoc]
  exact he.add_right hc

end Kpz.ThermalTransport.FiniteRow

