import Kpz.ThermalRegister.CellPlacement
import Kpz.ThermalTransport.ColourPivot

/-!
# Renewal blocks after expanding a cell

Each factor of a renewal product occupies an integer number of cells.
The first microscopic sites of the two tested cells therefore suffice
to identify every factor touched by the current.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse Kpz.ThermalTransport.Difference
open Kpz.ThermalState.Block
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

open Kpz.Yangian.Cells

namespace Kpz.ThermalTransport.Difference

variable {d m r o L x l N : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {α : Type} [Fintype α] [DecidableEq α]

def Aligned (m : ℕ) (B : List (Finset (Fin r))) : Prop :=
  ∀ b ∈ B, ∃ o t, b = sites r (m*o) (m*t)

lemma Aligned.represented [NeZero m] {B : List (Finset (Fin (m*r)))} (hb : Aligned m B)
    (hx : x+2 ≤ r) : Represented (sites (m*r) (m*x) (m*2)) B := by
  have hm := NeZero.pos m
  let a : Fin (m*r) := ⟨m*x,Nat.mul_lt_mul_of_pos_left (by omega) hm⟩
  let c : Fin (m*r) := ⟨m*(x+1),Nat.mul_lt_mul_of_pos_left (by omega) hm⟩
  refine ⟨{a,c},(card_insert_le _ _).trans (by simp),?_⟩
  intro b h hd
  obtain ⟨o,t,rfl⟩ := hb b h
  apply disjoint_left.mpr
  intro i hi hi'
  rw [mem_sites,← Nat.mul_add] at hi hi'
  rw [Nat.mul_add] at hi'
  by_cases hh : o ≤ x
  · exact disjoint_left.mp hd (mem_insert_self _ _)
      ((mem_sites a).mpr ⟨Nat.mul_le_mul_left _ hh,hi.1.trans_lt hi'.2⟩)
  have ho : o ≤ x+1 := by
    have hl := hi'.1.trans_lt hi.2
    exact Nat.le_of_lt_succ (lt_of_mul_lt_mul_left' hl)
  have he := Nat.mul_le_mul_left m (show x+1 ≤ o by omega)
  exact disjoint_left.mp hd (mem_insert_of_mem (mem_singleton_self _))
    ((mem_sites c).mpr ⟨Nat.mul_le_mul_left _ ho,he.trans_lt (hi'.1.trans_lt hi'.2)⟩)

lemma cellMap_inv_positive {A : Obs (d^m) r} (ha : 0 ≤ A) :
    0 ≤ (cellMap d m r).symm A := by
  rw [Matrix.nonneg_iff_posSemidef] at ha ⊢
  exact ha.submatrix (pack d m r)

variable [NeZero d] [NeZero m] {η : Bond (d^m)}

omit [NeZero m] in
theorem invariant_interval_cell (hc : ∀ i, η.Conserves (cellSpin (V.T i) m))
    (β : ℝ) (j : ℕ) :
    SpinInvariant V ((cellMap d m (j+1)).symm (state η β j)) := by
  intro a
  rw [commute_iff_eq]
  apply (cellMap d m (j+1)).injective
  rw [map_mul,map_mul,AlgEquiv.apply_symm_apply,cellMap_spin]
  exact (state_invariant η β (hc a) j).eq

theorem independent_cell_pad (hc : ∀ i, η.Conserves (cellSpin (V.T i) m))
    (β : ℝ) (js : List ℕ) (ho : o+(chain η β js).len ≤ r)
    (hl : ∀ j ∈ js, j+1 ≤ l) :
    ∃ B, Independent V ((cellMap d m r).symm (padL (d^m) 0 r o _ (chain η β js).mat))
      (m*l) (sites (m*r) (m*o) (m*(chain η β js).len)) B ∧ Aligned m B := by
  have hm := NeZero.pos m
  induction js generalizing o with
  | nil =>
    refine ⟨[],⟨by simp,by simp,?_,by simp,by simp,by simp⟩,by intro i; simp⟩
    intro i
    refine ⟨by simp, ?_⟩
    intro hi
    have hj : m*o ≤ i.val ∧ i.val < m*o+m*0 := (mem_sites _).mp hi
    simp at hj
    omega
  | cons j js ih =>
    let A := interval η β j
    let D := chain η β js
    change o+(A.len+D.len) ≤ r at ho
    have hd : o+A.len+D.len ≤ r := by omega
    have ha : o+A.len ≤ r := by omega
    obtain ⟨B,hp,ha'⟩ := ih hd (fun k hk => hl k (List.mem_cons_of_mem _ hk))
    change ∃ B, Independent V ((cellMap d m r).symm (padL (d^m) 0 r o _
      (tensor A.mat D.mat))) (m*l) (sites (m*r) (m*o) (m*(A.len+D.len))) B ∧ Aligned m B
    rw [pad_tensor _ _ ho,map_mul,cellMap_inv_pad ha,Nat.mul_add]
    rw [cellMap_inv_pad hd,Nat.mul_add] at hp
    rw [cellMap_inv_pad hd,Nat.mul_add]
    refine ⟨_,hp.extend _ (invariant_interval_cell hc β j)
      ((cellMap_inv_trace _).trans A.normalized) (Nat.mul_le_mul_left m (hl _ List.mem_cons_self))
      (Nat.mul_pos hm (Nat.succ_pos j)) ?_ (pad_support _),?_⟩
    · rw [← Nat.mul_add]; exact Nat.mul_le_mul_left m ha
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨o,j+1,rfl⟩
      exact ha' b hb

theorem independent_cell (hc : ∀ i, η.Conserves (cellSpin (V.T i) m))
    (β : ℝ) (js : List ℕ) (hr : span js 0 = r) (hl : ∀ j ∈ js, j+1 ≤ l) :
    ∃ B, Independent V ((cellMap d m r).symm ((chain η β js).atLength r))
      (m*l) univ B ∧ Aligned m B := by
  have hn : (chain η β js).len = r := (chain_length _ _ _).trans hr
  obtain ⟨B,hp,ha⟩ := independent_cell_pad hc β js (r:=r) (o:=0) (by omega) hl
  have hu : sites (m*r) (m*0) (m*(chain η β js).len) = univ := by
    rw [hn,Nat.mul_zero]
    ext i; simp only [mem_sites,mem_univ,iff_true]; omega
  rw [hu] at hp
  have eq {n : ℕ} (D : Segment (d^m)) (hD : D.len = n) :
      padL (d^m) 0 n 0 _ D.mat = D.atLength n := by
    subst n
    rw [padL_apply,Nat.cast_zero,add_zero,toMat_emb,Segment.atLength,dite_eq_left rfl]
  rw [eq _ hn] at hp
  exact ⟨B,hp,ha⟩

end Kpz.ThermalTransport.Difference
