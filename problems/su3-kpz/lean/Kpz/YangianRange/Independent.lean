import Kpz.YangianRange.Span

/-!
# Uniqueness modulo the two ends

With the two test sites separated by the diameter of the longest
term, every shorter term vanishes under projection, while exactly
one translate of the longest term survives. Thus no nonzero finite
combination can be supported solely at the two ends.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

open Kpz.ThermalHierarchy Periodic

variable {D : ∀ n, Obs d (n+2)} {F : ∀ L, Obs d L} {c g : Flows} {i j : Fin L}

lemma endsPart_pad (A : Obs d (m+1)) (hi : i.val = o) (hj : j.val = o+m) :
    endsPart i j (padL d 0 L o (m+1) A) = padL d 0 L o (m+1) (topPart A) := by
  have ht : occupied i (padL d 0 L o (m+1) A) = padL d 0 L o (m+1) (occupied 0 A) := by
    rw [occupied_apply,occupied_apply,ptr_pad (by omega) 0 _ (by simp [hi]),map_sub]
  rw [endsPart_apply,ht,topPart,endsPart_apply,occupied_apply j,occupied_apply (Fin.last m),
    ptr_pad (by omega) (Fin.last m) _ (by simp [hj]),map_sub]

lemma endsPart_interval (A : Obs d (m+1)) (hd : j.val = i.val + m) :
    endsPart i j (interval A L) = padL d 0 L i.val (m+1) (topPart A) := by
  rw [interval,map_sum,sum_eq_single_of_mem i.val (mem_range.mpr (by omega))]
  · exact endsPart_pad A rfl hd
  intro a _ ha
  rcases lt_or_gt_of_ne ha with he|he
  · exact endsPart_right (pad_before A j (by omega)) i
  exact endsPart_left (pad_after A i he) j

lemma endsPart_short (A : Obs d (m+1)) (hd : i.val + m < j.val) :
    endsPart i j (interval A L) = 0 := by
  rw [interval,map_sum]
  refine sum_eq_zero fun a _ => ?_
  by_cases ha : i.val < a
  · exact endsPart_left (pad_after A i ha) j
  exact endsPart_right (pad_before A j (by omega)) i

lemma endsPart_combination (D : ∀ n, Obs d (n+2)) (hc : m ∈ c.support)
    (hh : ∀ n ∈ c.support, n ≤ m) (hd : j.val = i.val + (m+1)) :
    endsPart i j (combination D L c) =
      (c m:ℂ) • padL d 0 L i.val (m+2) (topPart (D m)) := by
  rw [combination_sum,map_sum,sum_eq_single_of_mem m hc]
  · rw [← Complex.coe_smul,map_smul,endsPart_interval _ hd,traceFree_top]
  intro n hn hnm
  have := hh n hn
  rw [← Complex.coe_smul,map_smul,endsPart_short _ (by omega),smul_zero]

theorem combination_zero (hn : ∀ n, topPart (D n) ≠ 0)
    (he : Ends (fun L => combination D L c)) : c = 0 := by
  by_contra hc
  have hs := Finsupp.support_nonempty_iff.mpr hc
  let m := c.support.max' hs
  have ht : m ∈ c.support := max'_mem _ _
  obtain ⟨k,U,W,hk⟩ := he
  obtain ⟨L,hL,hl⟩ := (hk.and (eventually_ge_atTop (2*k+m+2))).exists
  let i : Fin L := ⟨k,by omega⟩
  let j : Fin L := ⟨k+m+1,by omega⟩
  have hi : i.val = k := rfl
  have hj : j.val = i.val + (m+1) := by dsimp [i,j]; omega
  have hz : endsPart i j (combination D L c) = 0 := by
    dsimp only at hL
    rw [hL,map_add,endsPart_left (pad_before U i (by omega)),
      endsPart_left (pad_after W i (by omega)),add_zero]
  rw [endsPart_combination D ht (fun n h => le_max' _ _ h) hj] at hz
  have hp := (smul_eq_zero.mp hz).resolve_left
    (Complex.ofReal_ne_zero.mpr (Finsupp.mem_support_iff.mp ht))
  apply hn m
  apply pad_injective (d:=d) (L:=L) (o:=i.val) (by omega)
  rw [map_zero,hp]

theorem combination_unique (hn : ∀ n, topPart (D n) ≠ 0)
    (hc : Ends (fun L => F L - combination D L c))
    (hg : Ends (fun L => F L - combination D L g)) : c = g := by
  apply sub_eq_zero.mp
  apply combination_zero hn
  exact (hg.sub hc).congr (Eventually.of_forall fun L => by rw [map_sub]; abel)

theorem ConservedFamily.classify {h : Obs d 2} {A : Obs d (m+1)}
    (B : ConservedFamily V h D) (hi : SpinInvariant V h) (hr : Rigid V (topPart h))
    (ha : Represents V A F) (hh : Aᴴ = A) (ht : ntr A = 0)
    (hc : InteriorCommutes F (interval h)) :
    ∃! c : Flows, width c ≤ m+1 ∧ Ends (fun L => F L - combination D L c) := by
  obtain ⟨c,hw,he⟩ := B.span hi hr ha hh ht hc
  exact ⟨c,⟨hw,he⟩,fun g hg => combination_unique B.top hg.2 he⟩

end Kpz.Yangian.Range
