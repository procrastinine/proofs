import Kpz.YangianBoundary.TwistSum

/-!
# Passing the spectral spin through the whole interval

The incoming probe changes its position one spin at a time. Terms
involving a spectator commute with the gate in pairs, so no error
accumulates in the ordered charge.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic

variable {N d L : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {p i j : Fin L}
    (Q : RationalSquare V) (t : ℝ) (b : Fin N)

private lemma interchange {R : Type*} [Ring R] {g r D P X Y T : R}
    (hg : g * (D+P) = (D-P) * g) (hr : r * (D+X-T) = (D-X-T) * r)
    (hp : Commute r (P-Y)) (hx : Commute g (X+Y)) (ht : Commute g T) :
    g * r * (D+(P+X)-(Y+T)) = (D-(P+X)-(Y+T)) * (g*r) := by
  rw [mul_assoc,show D+(P+X)-(Y+T) = (D+X-T)+(P-Y) by abel,mul_add,hr,hp.eq,
    ← add_mul,show D-X-T+(P-Y) = (D+P)-(X+Y)-T by abel,← mul_assoc,
    mul_sub,mul_sub,hg,hx.eq,ht.eq,← sub_mul,← sub_mul,
    show D-P-(X+Y)-T = D-(P+X)-(Y+T) by abel,mul_assoc]

theorem row_exchange {l : Word p} (hd : (nodes l).Nodup) (hz : ∀ a ∈ l, a.shift = 0) :
    row Q l t * ((t:ℂ) • loc p (V.T b) + links V b p (nodes l) - triangle V b (nodes l)) =
      ((t:ℂ) • loc p (V.T b) - links V b p (nodes l) - triangle V b (nodes l)) * row Q l t := by
  induction l with
  | nil => simp [row_nil,nodes,links,triangle]
  | cons a l ih =>
    change (a.site :: nodes l).Nodup at hd
    rw [List.nodup_cons] at hd
    have hs := ih hd.2 (fun z h => hz _ (List.mem_cons_of_mem _ h))
    rw [row_cons,show nodes (a::l) = a.site::nodes l from rfl,links,triangle]
    exact interchange (gate_exchange Q t b (hz _ List.mem_cons_self)) hs
      (row_links Q t b l hd.2 a.fresh.symm hd.1)
      (gate_links Q t b a (not_probe l) hd.1)
      (gate_spectator Q t b a (not_probe l) hd.1)

lemma links_sum {l : List (Fin L)} (hd : l.Nodup) (i : Fin L) :
    links V b i l = ∑ j ∈ l.toFinset, wedge V b i j := by
  induction l with
  | nil => simp [links]
  | cons j l ih =>
    rw [List.nodup_cons] at hd
    rw [links,List.toFinset_cons,Finset.sum_insert (by simpa using hd.1),ih hd.2]

lemma triangle_sum {l : List (Fin L)} (hs : l.Pairwise (· < ·)) :
    triangle V b l = ∑ j ∈ l.toFinset, ∑ i ∈ l.toFinset.filter (· < j), wedge V b i j := by
  induction l with
  | nil => simp [triangle]
  | cons k l ih =>
    rw [List.pairwise_cons] at hs
    have hd : l.Nodup := hs.2.imp fun e => ne_of_lt e
    have he : k ∉ l.toFinset := by
      intro h
      exact lt_irrefl k (hs.1 _ (List.mem_toFinset.mp h))
    have hf : (insert k l.toFinset).filter (· < k) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro i hi
      rcases mem_insert.mp hi with rfl|h
      · exact lt_irrefl _
      exact (hs.1 i (List.mem_toFinset.mp h)).not_gt
    rw [triangle,links_sum b hd,ih hs.2,List.toFinset_cons,Finset.sum_insert he,hf,
      sum_empty,zero_add,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [filter_insert,ite_eq_left (hs.1 _ (List.mem_toFinset.mp hj)),Finset.sum_insert
      (fun h => he (mem_filter.mp h).1)]

end Kpz.Yangian.BoundaryRow
