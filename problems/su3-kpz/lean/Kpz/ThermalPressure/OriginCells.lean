import Kpz.ThermalPressure.OriginModule
import Kpz.ThermalPressure.OriginSweep
import Kpz.ThermalTransport.LocalMatrix
import Kpz.ThermalTransport.Truncation

/-!
# Cell vectors in terms of single sites

The thermal state is built on cells of several sites, whereas the sweeps of a row pass over
the sites one at a time. A local vector of the cell algebra is written here as an operator on
the sites of a box. The sites outside its support are idle, and conversely an operator that is
idle outside a window of sites gives a vector supported on the corresponding cells.
-/

noncomputable section

open Matrix Filter Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.LaxFamily Kpz.Setting
open Kpz.ThermalTransport Kpz.ThermalState
open Kpz.Yangian Kpz.Yangian.Cells
open scoped Topology Matrix.Norms.L2Operator

namespace Kpz.ThermalPressure.Origin

/-! ### Supports in cells and in single sites -/

section Supports

variable {d m : ℕ} [NeZero d] [NeZero m]

omit [NeZero d] [NeZero m] in
lemma commute_loc_of_comm {D L : ℕ} {p : Fin L} {Z : ChainOp D L} (h : (siteMU p).Comm Z)
    (A : Matrix (Fin D) (Fin D) ℂ) : Commute Z (loc p A) := by
  change Commute Z (Kpz.CurrentBound.locAlg p A)
  rw [Matrix.matrix_eq_sum_single A,map_sum]
  refine Commute.sum_right _ _ _ fun i _ => ?_
  rw [map_sum]
  refine Commute.sum_right _ _ _ fun j _ => ?_
  have e : Matrix.single i j (A i j) = A i j • eu i j := by
    rw [eu,Matrix.smul_single,smul_eq_mul,mul_one]
  rw [e,map_smul]
  exact Commute.smul_right (show Commute Z (loc p (eu i j)) from h i j) _

omit [NeZero d] [NeZero m] in
/-- A cell operator acting as the identity on a cell acts as the identity on its sites. -/
lemma site_of_cell {L : ℕ} {p : Fin L} {Y : ChainOp d (m*L)}
    (h : (siteMU p).Comm (cellMap d m L Y)) (a : Fin m) (A : Matrix (Fin d) (Fin d) ℂ) :
    Commute Y (loc (index m L (p,a)) A) := by
  have := commute_loc_of_comm h (inside a A)
  rw [← cellMap_loc] at this
  have e := this.map (cellMap d m L).symm
  simpa only [AlgEquiv.symm_apply_apply] using e

omit [NeZero d] [NeZero m] in
lemma single_prod (x y : Fin m → Fin d) :
    (Matrix.single x y (1:ℂ) : ChainOp d m) =
      ((List.finRange m).map fun a => loc a (eu (x a) (y a))).prod := by
  rw [list_prod_loc _ _ (List.nodup_finRange m)]
  ext w w'
  simp only [tpv,List.mem_finRange,if_true,eu,Matrix.single_apply]
  by_cases hw : x = w ∧ y = w'
  · obtain ⟨rfl,rfl⟩ := hw
    simp
  · rw [if_neg hw]
    have : ∃ a, ¬ (x a = w a ∧ y a = w' a) := by
      by_contra hc
      push Not at hc
      exact hw ⟨funext fun a => (hc a).1,funext fun a => (hc a).2⟩
    obtain ⟨a,ha⟩ := this
    exact (Finset.prod_eq_zero (Finset.mem_univ a) (if_neg ha)).symm

omit [NeZero d] [NeZero m] in
/-- A cell operator whose sites in a cell are idle acts as the identity on that cell. -/
lemma cell_of_site {L : ℕ} {p : Fin L} {Y : ChainOp d (m*L)}
    (h : ∀ a A, Commute Y (loc (index m L (p,a)) A)) : (siteMU p).Comm (cellMap d m L Y) := by
  intro X X'
  change cellMap d m L Y * loc p (eu X X') = loc p (eu X X') * cellMap d m L Y
  set x := finFunctionFinEquiv.symm X
  set y := finFunctionFinEquiv.symm X'
  have hu : (eu X X' : Matrix (Fin (d^m)) (Fin (d^m)) ℂ) =
      Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv (Matrix.single x y (1:ℂ)) := by
    ext i j
    simp only [eu,Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.single_apply,x,y,
      Equiv.symm_apply_eq,Equiv.apply_symm_apply]
  have hl : loc p (eu X X') = cellMap d m L
      (((List.finRange m).map fun a => loc (index m L (p,a)) (eu (x a) (y a))).prod) := by
    rw [hu,single_prod]
    change Kpz.CurrentBound.locAlg p ((Matrix.reindexAlgEquiv ℂ ℂ finFunctionFinEquiv)
      (((List.finRange m).map fun a => loc a (eu (x a) (y a))).prod)) = _
    rw [map_list_prod,map_list_prod,map_list_prod,List.map_map,List.map_map,List.map_map]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    simp only [Function.comp_apply]
    rw [cellMap_loc]
    rfl
  rw [hl,← map_mul,← map_mul]
  congr 1
  exact (Commute.list_prod_right _ _ fun W hW => by
    obtain ⟨a,-,rfl⟩ := List.mem_map.mp hW
    exact h a _).eq

omit [NeZero d] [NeZero m] in
lemma site_index {L : ℕ} (k : Fin (m*L)) :
    ∃ j : Fin L, ∃ a : Fin m, index m L (j,a) = k ∧ m*j.val ≤ k.val ∧ k.val < m*j.val + m := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; exact absurd k.isLt (by simp)
    · exact h
  have hj : k.val / m < L := Nat.div_lt_of_lt_mul (by simp)
  refine ⟨⟨k.val / m,hj⟩,⟨k.val % m,Nat.mod_lt _ hm⟩,Fin.ext ?_,?_,?_⟩
  · rw [index_val]
    exact Nat.mod_add_div _ _
  · exact Nat.mul_div_le _ _
  · have := Nat.mod_add_div k.val m
    have := Nat.mod_lt k.val hm
    simp only
    omega

omit [NeZero m] in
/-- Single sites outside the cells of the box `[n-s, n+s]` are idle for the box matrix of a
cell vector supported on `[-s, s]`. -/
lemma box_idle {s n : ℕ} {a : Hs (d^m)} (ha : a ∈ HL (Iv (-(s:ℤ)) (2*s+1)))
    (k : Fin (m*(2*n+1))) (hk : k.val < m*(n-s) ∨ m*(n+s+1) ≤ k.val) (A : Matrix (Fin d) (Fin d) ℂ) :
    Commute ((cellMap d m (2*n+1)).symm (toMat (-(n:ℤ)) (2*n+1) a)) (loc k A) := by
  obtain ⟨j,b,rfl,h1,h2⟩ := site_index k
  apply site_of_cell
  rw [AlgEquiv.apply_symm_apply]
  apply comm_toMat ha
  simp only [Iv,Set.mem_setOf_eq,not_and_or,not_le,not_lt]
  rcases hk with hk | hk
  · left
    have : j.val < n - s := by
      by_contra hc
      have : m*(n-s) ≤ m*j.val := Nat.mul_le_mul_left m (by omega)
      omega
    omega
  · right
    have : n + s + 1 ≤ j.val := by
      by_contra hc
      have : m*j.val + m ≤ m*(n+s+1) := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left m (by omega)
      omega
    push_cast
    omega

omit [NeZero m] in
/-- The cell support of a cell operator whose single sites are idle outside a window. -/
lemma cell_support {L : ℕ} {Y : ChainOp d (m*L)} {lo hi : ℕ}
    (hY : ∀ k : Fin (m*L), (k.val + 2 ≤ m*lo ∨ m*(hi+1) - 1 ≤ k.val) →
      ∀ A, Commute Y (loc k A)) (b : ℤ) :
    emb b L (cellMap d m L Y) ∈ HL (Iv (b + lo - 1) (hi + 2 - lo)) := by
  apply emb_mem_of_comm
  intro j hj
  apply cell_of_site
  intro a A
  apply hY
  rw [index_val]
  simp only [Iv,Set.mem_setOf_eq,not_and_or,not_le,not_lt] at hj
  rcases hj with hj | hj
  · left
    have : j.val + 1 < lo := by omega
    have h1 : m*(j.val+1) + m ≤ m*lo := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left m this
    have := a.isLt
    rw [Nat.mul_succ] at h1
    omega
  · right
    have : hi + 1 ≤ j.val := by omega
    have : m*(hi+1) ≤ m*j.val := Nat.mul_le_mul_left m this
    omega

end Supports

/-! ### Sweeps of cell vectors -/

section Sweeps

variable {d m : ℕ} [NeZero d] [NeZero m] {α : Type} [Fintype α] [DecidableEq α]
  (G : ℝ → Gate α d) {P : ℝ → Gate (Fin d) d}

/-- The single-site form of the box matrix of a cell vector. -/
def boxSites (a : Loc (d^m)) (N : ℕ) : ChainOp d (m*(2*N+1)) :=
  (cellMap d m (2*N+1)).symm (toMat (-(N:ℤ)) (2*N+1) (a : Hs (d^m)))

omit [NeZero m] in
lemma sweep_cells (hG : ∀ u {r : ℕ} (Y : ChainOp d r), (G u).TcU Y = (P u).TcU Y)
    (u : ℝ) (a : Loc (d^m)) (N : ℕ) :
    (finiteSweep (cellGate (G u) m) a N : Hs (d^m)) =
      emb (-(N:ℤ)) (2*N+1) (cellMap d m (2*N+1) ((P u).TcU (boxSites a N))) := by
  change emb _ _ ((cellGate (G u) m).TcU (toMat (-(N:ℤ)) (2*N+1) (a : Hs (d^m)))) = _
  rw [← hG u,← tcu_cellGate,boxSites,AlgEquiv.apply_symm_apply]

omit [NeZero d] [NeZero m] in
lemma norm_cellMap {L : ℕ} (X : ChainOp d (m*L)) : ‖cellMap d m L X‖ = ‖X‖ := by
  rw [cellMap,Matrix.coe_reindexAlgEquiv,reindex_norm]

omit [NeZero m] in
lemma box_norm {s N : ℕ} {a : Loc (d^m)} (ha : Supported a s) (hN : s ≤ N) :
    ‖boxSites a N‖ ≤ ‖boxMatrix s a‖ := by
  have h := ((⟨ha,le_rfl⟩ : Test s ‖boxMatrix s a‖ a).grow hN).bound
  rw [← norm_cellMap,boxSites,AlgEquiv.apply_symm_apply]
  exact h

variable {η : Bond (d^m)} {β : ℝ} (g : GibbsLimit η β)

omit [NeZero m] in
lemma embed_box_le {N : ℕ} (X : ChainOp d (m*(2*N+1))) :
    ‖g.form.embed (boxVector N (cellMap d m (2*N+1) X))‖ ≤ ‖X‖ :=
  (Test.thermal (test_boxVector (A := cellMap d m (2*N+1) X) le_rfl) g).trans_eq (norm_cellMap X)

end Sweeps

end Kpz.ThermalPressure.Origin
