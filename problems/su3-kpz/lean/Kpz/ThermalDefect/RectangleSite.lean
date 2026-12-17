import Kpz.ThermalDefect.RectangleBeam

/-!
# The local thermal identity from single-register data

The factorization is uniform up to the boundary. A trivial register can
have any positive dimension, since its normalized trace equals one.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter
open scoped Matrix.Norms.Operator ContDiff Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalDefect

variable {d n : ℕ} [NeZero d] {ι κ μ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]
  {X : Term ι d} {Y : Term κ d} {Z : Term μ d}

open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy
variable {N m : ℕ} [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
    {Q : RationalSquare V} {c : Flows}

variable {F : ℝ → Term ι d} {H : ℝ → Term κ d}

open Kpz.Profile.Cut.Jet


open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell Kpz.Profile.Scatter
open Kpz.ThermalState.Fusion
variable {k a s b : ℕ} [NeZero k] {site i : RowIndex k}
namespace Slots


namespace PhysicalFamily

variable (D : PhysicalFamily Q site) {T : AtomTable}


def labels (k a s : ℕ) : Finset (RowIndex k) :=
  if h : 0 < a ∧ a < k ∧ 0 < s then {(⟨a-1,by omega⟩,s-1)} else ∅

omit [NeZero k] in
lemma mem_labels (a s : ℕ) (j : RowIndex k) :
    j ∈ labels k a s ↔ j.1.val+1 = a ∧ j.2+1 = s := by
  rcases j with ⟨b,r⟩
  unfold labels
  split <;> simp [Fin.ext_iff] <;> omega

omit [NeZero k] in
lemma separated (a s c r : ℕ) (hd : a ≠ c ∨ s ≠ r) :
    Disjoint (labels k a s) (labels k c r) := by
  rw [Finset.disjoint_left]
  intro j hj ht
  rw [mem_labels] at hj ht
  omega

omit [NeZero d] [NeZero k] in
lemma factor (a s : ℕ) (u : ℝ) :
    Factors D.rows u (labels k a s) ((D.row a s).realBeam u) := by
  unfold labels
  split
  next h =>
    let j : RowIndex k := (⟨a-1,by omega⟩,s-1)
    have he : D.rows j = D.row a s := by
      simp only [rows,j]
      rw [Nat.sub_add_cancel h.1,Nat.sub_add_cancel h.2.2]
    rw [← he]
    exact Factors.leaf j
  next h => exact Factors.idle _ (D.trivial _ _ (by omega))

omit [NeZero d] [NeZero k] in
lemma horizontalFactors (i : RowIndex k) (u : ℝ) :
    Factors D.rows u (Fusion.H i) (D.horizontalBeam i u) := by
  have hd := separated (k:=k) (i.1.val+1) (i.2+2) (i.1.val+1) i.2 (by omega)
  have he : Fusion.H i = Finset.disjUnion _ _ hd := by
    ext ⟨b,r⟩
    rw [mem_disjUnion,mem_labels,mem_labels,Fusion.H]
    split <;> simp [Fin.ext_iff] <;> omega
  rw [he]
  exact (D.factor _ _ u).append _ (D.factor _ _ u) hd

omit [NeZero d] [NeZero k] in
lemma verticalFactors (i : RowIndex k) (u : ℝ) :
    Factors D.rows u (Fusion.V i) (D.verticalBeam i u) := by
  have hd := separated (k:=k) (i.1.val+2) (i.2+1) i.1.val (i.2+1) (by omega)
  have he : Fusion.V i = Finset.disjUnion _ _ hd := by
    ext ⟨b,r⟩
    rw [mem_disjUnion,mem_labels,mem_labels,Fusion.V]
    simp
    omega
  rw [he]
  exact ((D.factor _ _ u).append _ (D.factor _ _ u) hd).phase _ _

variable {D}

theorem spectrum.fusion (h : D.spectrum T) (i : RowIndex k) (u : ℝ) :
    Splits D.rows (siteSource site T (fun _ _ => 0)) i u :=
  ⟨_,_,D.horizontalFactors i u,D.verticalFactors i u,h.beam i u,h.source i u⟩

theorem spectrum.siteLaw (h : D.spectrum T) : SiteLaw D.rows (siteSource site T (fun _ _ => 0)) :=
  ⟨h.interior,h.fusion⟩

end PhysicalFamily
end Slots
end Kpz.ThermalDefect
