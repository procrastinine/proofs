import Kpz.YangianRange.Attachments

/-!
# Reading the highest width of a commutator

Test two sites separated by the width of the density. If a translated
bond and a density overlap and cover both sites, the bond must have
been attached to the left or to the right of the density.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

variable {a b : ℕ} {i j : Fin L} {h : Obs d 2} {A : Obs d (m+1)}

lemma projected_zero (h : Obs d 2) (X : Obs d n)
    (he : ¬(b < a+2 ∧ a < b+n ∧ (a ≤ i.val ∨ b ≤ i.val) ∧
      (j.val < a+2 ∨ j.val < b+n))) :
    endsPart i j (adM (padL d 0 L a 2 h) (padL d 0 L b n X)) = 0 := by
  by_cases h₁ : a+2 ≤ b
  · rw [ad_eq_zero (commute_separate (pad_before _) ((pad_after _).weaken h₁)).eq,map_zero]
  by_cases h₂ : b+n ≤ a
  · rw [ad_eq_zero (commute_separate (pad_before _) ((pad_after _).weaken h₂)).symm.eq,map_zero]
  by_cases h₃ : i.val < a ∧ i.val < b
  · have ha := pad_after (n:=L) h i h₃.1
    have hb := pad_after (n:=L) X i h₃.2
    exact endsPart_left ((siteMU i).comm_sub ((siteMU i).comm_mul ha hb)
      ((siteMU i).comm_mul hb ha)) j
  have ha := pad_before (n:=L) (o:=a) h j (by omega)
  have hb := pad_before (n:=L) (o:=b) X j (by omega)
  exact endsPart_right ((siteMU j).comm_sub ((siteMU j).comm_mul ha hb)
    ((siteMU j).comm_mul hb ha)) i

lemma ad_interval (h : Obs d 2) (A : Obs d (m+1)) (L : ℕ) :
    adM (interval h L) (interval A L) =
      ∑ a ∈ range (L-1), ∑ b ∈ range (L-m),
        adM (padL d 0 L a 2 h) (padL d 0 L b (m+1) A) := by
  rw [interval,ad_apply,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact sum_congr rfl fun a _ => (map_sum (adM (padL d 0 L a 2 h))
    (fun b => padL d 0 L b (m+1) A) _)

lemma projected_shorter (h : Obs d 2) (A : Obs d (m+1)) (hd : i.val + (m+1) < j.val) :
    endsPart i j (adM (interval h L) (interval A L)) = 0 := by
  rw [ad_interval,map_sum]
  refine sum_eq_zero fun a _ => ?_
  rw [map_sum]
  exact sum_eq_zero fun b _ => projected_zero _ _ (by omega)

lemma projected_ends (h : Obs d 2) (U W : Obs d n) (hl : n < i.val) (hr : i.val+n+1 < L) :
    endsPart i j (adM (interval h L) (padL d 0 L 0 n U + padL d 0 L (L-n) n W)) = 0 := by
  rw [map_add,map_add]
  have haux (X : Obs d n) (b : ℕ) (hb : b = 0 ∨ b = L-n) :
      endsPart i j (adM (interval h L) (padL d 0 L b n X)) = 0 := by
    rw [interval,ad_apply,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,map_sum]
    refine sum_eq_zero fun a _ => ?_
    by_cases h₁ : a+2 ≤ b ∨ b+n ≤ a
    · exact projected_zero _ _ (by omega)
    rcases hb with rfl|rfl
    · have ha := pad_before (n:=L) (o:=a) h i (by omega)
      have hx := pad_before (n:=L) (o:=0) X i (by omega)
      exact endsPart_left ((siteMU i).comm_sub ((siteMU i).comm_mul ha hx)
        ((siteMU i).comm_mul hx ha)) j
    exact projected_zero _ _ (by omega)
  rw [haux U 0 (Or.inl rfl),haux W _ (Or.inr rfl),add_zero]

lemma projected_full_pad (ha : Full A) (hl : i.val = o) (hr : j.val = o+m) :
    endsPart i j (padL d 0 L o (m+1) A) = padL d 0 L o (m+1) A := by
  apply endsPart_fix
  · rw [ptr_pad (by omega) 0 _ (by simp [hl]),ha.left,map_zero]
  rw [ptr_pad (by omega) (Fin.last m) _ (by simp [hr]),ha.right,map_zero]

lemma projected_term (hm : 1 ≤ m) (hh : Full h) (ha : Full A)
    (hd : j.val = i.val + (m+1)) (a b : ℕ) :
    endsPart i j (adM (padL d 0 L a 2 h) (padL d 0 L b (m+1) A)) =
      (if a = i.val then if b = i.val+1 then
        padL d 0 L i.val (m+2) (dLeft h m A) else 0 else 0) -
      (if a = i.val+m then if b = i.val then
        padL d 0 L i.val (m+2) (dRight h m A) else 0 else 0) := by
  by_cases hl : a = i.val ∧ b = i.val+1
  · rcases hl with ⟨rfl,rfl⟩
    rw [ite_eq_left rfl,ite_eq_left rfl,ite_eq_right (by omega),sub_zero,
      ← projected_full_pad (dLeft_full hm hh ha) rfl hd,dLeft_apply,suffixPad,← pad_ad (by omega),
      pad_nested (by omega) (by omega),pad_nested (by omega) (by omega),add_zero]
  by_cases hr : a = i.val+m ∧ b = i.val
  · rcases hr with ⟨rfl,rfl⟩
    rw [ite_eq_right (by omega),ite_eq_left rfl,ite_eq_left rfl,zero_sub,
      ← projected_full_pad (dRight_full hm hh ha) rfl hd,dRight_apply,prefixPad,map_neg,
      map_neg,neg_neg,← pad_ad (by omega),pad_nested (by omega) (by omega),
      pad_nested (by omega) (by omega),add_zero]
  rw [projected_zero _ _ (by omega)]
  split_ifs <;> first | omega | simp_all only [sub_zero]
theorem projected_interval (hm : 1 ≤ m) (hh : Full h) (ha : Full A)
    (hd : j.val = i.val + (m+1)) :
    endsPart i j (adM (interval h L) (interval A L)) =
      padL d 0 L i.val (m+2) (dLeft h m A - dRight h m A) := by
  rw [ad_interval,map_sum]
  simp only [map_sum,projected_term hm hh ha hd,sum_sub_distrib]
  rw [sum_eq_single_of_mem i.val (mem_range.mpr (by omega : i.val < L-1))
      (fun a _ ha => by simp only [ite_eq_right ha,sum_const_zero]),
    sum_eq_single_of_mem (i.val+m) (mem_range.mpr (by omega : i.val+m < L-1))
      (fun a _ ha => by simp only [ite_eq_right ha,sum_const_zero])]
  simp only [ite_true,sum_ite_eq',ite_eq_left (mem_range.mpr (by omega : i.val+1 < L-m)),
    ite_eq_left (mem_range.mpr (by omega : i.val < L-m)),map_sub]

theorem balanced_of_interior {F : ∀ L, Obs d L} {A : Obs d (m+2)}
    (hh : Full h) (he : Ends (fun L => F L - interval A L))
    (hc : InteriorCommutes F (interval h)) : Balanced h (topPart A) := by
  obtain ⟨k,hk⟩ := hc
  obtain ⟨n,U,W,he⟩ := he.add (shorter_ends A)
  obtain ⟨L,hL,he,hs⟩ :=
    (hk.and (he.and (eventually_ge_atTop (2*(k+n+m+3))))).exists
  let i : Fin L := ⟨k+n+1,by omega⟩
  let j : Fin L := ⟨i.val+(m+2),by dsimp [i]; omega⟩
  have hi : i.val = k+n+1 := rfl
  have hj : j.val = i.val + (m+2) := rfl
  have hz : endsPart i j (adM (interval h L) (F L)) = 0 := by
    have hx : (siteMU i).Comm (adM (F L) (interval h L)) :=
      fun a b => (hL i (by omega) (by omega) (eu a b)).eq
    rw [show adM (interval h L) (F L) = -adM (F L) (interval h L) by
      rw [ad_apply,ad_apply]; abel,map_neg,endsPart_left hx,neg_zero]
  have hf : F L = interval (topPart A) L + interval (shorter A) L +
      (padL d 0 L 0 n U + padL d 0 L (L-n) n W) := by dsimp only at he; rw [← he]; abel
  rw [hf,map_add,map_add,map_add,map_add,projected_ends _ _ _ (by omega) (by omega),
    projected_shorter h (shorter A) (by omega),add_zero,add_zero,
    projected_interval (by omega) hh (topPart_full A) hj] at hz
  apply sub_eq_zero.mp
  apply pad_injective (d:=d) (o:=i.val) (L:=L) (by omega)
  rw [map_zero]
  exact hz

end Kpz.Yangian.Range
