import Kpz.ThermalPressure.BandWeight
import Kpz.ThermalState.FusionLattice
import Kpz.Profile.ScatterRowSum

/-!
# Reversing a thermal neighbour sum with zero boundary values
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


namespace RowSum

variable {M : ℝ} {C : Cutoff} {i j : RowIndex d}

open Finset
def nextRow (i : RowIndex d) : RowIndex d := (i.1,i.2+1)

@[simp] lemma width_next (i : RowIndex d) : width (nextRow i) = width i+1 := by
  simp [width,nextRow]

lemma horizontal_iff : j ∈ H i ↔ j = nextRow i ∨ i = nextRow j := by
  rcases i with ⟨a,i⟩
  rcases j with ⟨b,j⟩
  cases i
  · simp [H,nextRow]
  · simp [H,nextRow,eq_comm (a:=a),eq_comm (a:=_+1)]
    grind

lemma vertical_iff : j ∈ V i ↔ j.2 = i.2 ∧
    (j.1.val + 1 = i.1.val ∨ i.1.val + 1 = j.1.val) := by
  rcases i with ⟨a,i⟩
  rcases j with ⟨b,j⟩
  simp [V,eq_comm,and_comm]

lemma H_symm (i j : RowIndex d) : j ∈ H i ↔ i ∈ H j := by
  rw [horizontal_iff,horizontal_iff,or_comm]

lemma V_symm (i j : RowIndex d) : j ∈ V i ↔ i ∈ V j := by
  rw [vertical_iff,vertical_iff,eq_comm (a:=j.2),or_comm]

lemma mask_pair (C : Cutoff) (hm : 1 ≤ M) (hj : j ∈ H i ∨ j ∈ V i)
    (h : j ∉ rowSupport d M) :
    C.atScale M (width i) = 0 ∧ C.atScale M (width j) = 0 := by
  have hl : 3*M < width j := lt_of_not_ge fun hn =>
    h (by rw [rowSupport,mem_product,mem_range];exact ⟨mem_univ _,Nat.le_floor (by
      rw [Nat.cast_succ];exact hn)⟩)
  have hh : width j ≤ width i + 1 := by
    rcases hj with hj | hj
    · rcases horizontal_iff.mp hj with rfl|rfl <;> rw [width_next]
      linarith
    · unfold width
      rw [(vertical_iff.mp hj).1]
      linarith
  exact ⟨C.scale_right (by linarith) (by linarith),C.scale_right (by linarith) (by linarith)⟩

theorem swap {α : Type*} [DecidableEq α] (S : Finset α) (A : α → Finset α)
    (ha : ∀ i j, j ∈ A i ↔ i ∈ A j) (F : α → α → ℝ)
    (hf : ∀ i ∈ S, ∀ j ∈ A i, j ∉ S → F i j = 0 ∧ F j i = 0) :
    ∑ i ∈ S, ∑ j ∈ A i, F i j = ∑ i ∈ S, ∑ j ∈ A i, F j i := by
  have he (f : α → α → ℝ) (h : ∀ i ∈ S, ∀ j ∈ A i, j ∉ S → f i j = 0) :
      ∑ i ∈ S, ∑ j ∈ A i, f i j = ∑ i ∈ S, ∑ j ∈ S, if j ∈ A i then f i j else 0 := by
    refine sum_congr rfl fun i hi => ?_
    rw [←sum_filter]
    exact (sum_subset (fun j hj => (mem_filter.mp hj).2) (fun j hj hn =>
      h i hi j hj (fun hv => hn (mem_filter.mpr ⟨hv,hj⟩)))).symm
  rw [he F (fun i hi j hj hn => (hf i hi j hj hn).1),
    he (fun i j => F j i) (fun i hi j hj hn => (hf i hi j hj hn).2),sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by simp only [ha i j]

lemma reciprocity (C : Cutoff) (hm : 1 ≤ M)
    (A : RowIndex d → Finset (RowIndex d)) (ha : ∀ i j, j ∈ A i ↔ i ∈ A j)
    (hg : ∀ i j, j ∈ A i → j ∈ H i ∨ j ∈ V i) (w p : RowIndex d → ℝ) :
    ∑ i ∈ rowSupport d M, C.atScale M (width i) * w i * ∑ j ∈ A i, p j =
      ∑ i ∈ rowSupport d M, p i * ∑ j ∈ A i, C.atScale M (width j) * w j := by
  simp only [Finset.mul_sum]
  refine (swap _ A ha (fun i j => C.atScale M (width i)*w i*p j) ?_).trans ?_
  · intro i _ j hj hn
    obtain ⟨hl,hr⟩ := mask_pair C hm (hg _ _ hj) hn
    simp [hl,hr]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

end RowSum

end Kpz.ThermalPressure
