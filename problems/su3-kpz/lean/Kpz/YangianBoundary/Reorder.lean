import Kpz.YangianBoundary.Slide

/-!
# The partition function depends only on the assigned rapidities

The field part of the finite interaction is kept on every site,
including unused registers. Subtracting its free log partition
function makes an unused register contribute exactly zero.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic

variable {N d L : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) (μ : ℝ) {p : Fin L}

def field (v : Fin N → ℝ) (μ : ℝ) (V : Rep G (Fin d)) (L : ℕ) : ChainOp d L :=
  (-μ) • charge (V.act v)

omit [NeZero d] in
lemma field_herm (V : Rep G (Fin d)) (L : ℕ) :
    (field v μ V L)ᴴ = field v μ V L := by
  rw [field, conjTranspose_smul, star_trivial, charge_star (V.act_herm v)]

def system (l : Word p) : Cell Flows where
  ι := Cfg d L
  H x := field v μ V L + interaction Q l x
  hermitian x := by rw [conjTranspose_add, field_herm, interaction_star]
  affine x y a b h := by
    rw [map_add, map_smul, map_smul, smul_add, smul_add]
    conv => rhs; rw [add_add_add_comm, ← add_smul, h, one_smul]
  weight := 1
  nonneg := zero_le_one
  offset := Real.log (partition (field v μ V L) 1).re

lemma system_value (l : Word p) (x : Flows) :
    (system Q v μ l).value x =
      Real.log (partition (field v μ V L + interaction Q l x) 1).re -
        Real.log (partition (field v μ V L) 1).re := by
  simp only [Cell.value,system,one_mul]
  rfl

lemma swap {r l : Word p} {a b : Letter p}
    (h : ((r++b::a::l).map Letter.site).Nodup) (x : Flows) :
    (system Q v μ (r++b::a::l)).value x = (system Q v μ (r++a::b::l)).value x := by
  rw [List.map_append, List.map_cons, List.map_cons, List.nodup_append'] at h
  obtain ⟨_,h,hd⟩ := h
  simp only [List.nodup_cons, List.mem_cons, not_or] at h
  obtain ⟨⟨hba,hb⟩,ha,_⟩ := h
  have h₁ (u : ℝ) :
      SemiconjBy (step Q (Ne.symm hba)) (row Q (r++b::a::l) u) (row Q (r++a::b::l) u) := by
    rw [row_append, row_append, row_cons, row_cons, row_cons, row_cons,
      ← mul_assoc (gate Q b u), ← mul_assoc (gate Q a u)]
    have H := step_free Q (Ne.symm hba) u (l := r)
      (fun h => hd h (by simp)) (fun h => hd h (by simp))
    exact SemiconjBy.mul_right H ((step_move Q (Ne.symm hba) u).mul_right
      (step_free Q (Ne.symm hba) u ha hb))
  have h₂ : Commute (step Q (Ne.symm hba)) (field v μ V L) :=
    (step_spin Q (Ne.symm hba) v).smul_right _
  obtain ⟨hu,hw⟩ := step_unitary Q (Ne.symm hba)
  rw [system_value, system_value, slide_partition hu hw
    (SemiconjBy.add_right h₂ (through_interaction Q h₁ x))]

lemma reorder_from {l k : Word p} (h : l.Perm k) (x : Flows) (r : Word p)
    (hn : ((r++l).map Letter.site).Nodup) :
    (system Q v μ (r++l)).value x = (system Q v μ (r++k)).value x := by
  induction h generalizing r with
  | nil => rfl
  | cons a _ ih =>
    simpa only [List.append_assoc, List.singleton_append] using
      ih (r++[a]) (by simpa only [List.append_assoc,List.singleton_append] using hn)
  | swap a b l => exact swap Q v μ hn x
  | trans h₁ h₂ ih₁ ih₂ =>
    exact (ih₁ r hn).trans (ih₂ r (((h₁.append_left r).map Letter.site).nodup_iff.mp hn))

theorem reorder {l k : Word p} (h : l.Perm k) (hn : (l.map Letter.site).Nodup) (x : Flows) :
    (system Q v μ l).value x = (system Q v μ k).value x :=
  reorder_from Q v μ h x [] hn

end Kpz.Yangian.BoundaryRow
