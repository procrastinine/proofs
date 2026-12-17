import Kpz.ThermalPressure.RowPair

/-!
# Cancellation of the horizontal errors and exact transfer to the band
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

def boundary (C : Cutoff) (M : ℝ) (w : RowIndex d → ℝ) (i : RowIndex d) :=
  ∑ j ∈ H i, (C.atScale M (width j) - C.atScale M (width i)) * w j

def increment (C : Cutoff) (M : ℝ) (w : RowIndex d → ℝ) (i : RowIndex d) :=
  C.atScale M (width i) * w i - C.atScale M (width (nextRow i)) * w (nextRow i)

lemma flux (C : Cutoff) (hm : 1 ≤ M) (w : RowIndex d → ℝ)
    (A : RowIndex d → RowIndex d → ℝ) (ha : ∀ i j, A i j = -A j i) :
    ∑ i ∈ rowSupport d M, C.atScale M (width i) * w i * ∑ j ∈ H i, A i j =
      ∑ i ∈ rowSupport d M, increment C M w i * A i (nextRow i) := by
  let f := fun (i j : RowIndex d) =>
    if i = nextRow j then C.atScale M (width i)*w i*A i j else 0
  have hs := swap (rowSupport d M) H H_symm f (by
    intro i _ j hj hn
    obtain ⟨hi,hj'⟩ := mask_pair C hm (Or.inl hj) hn
    simp [f,hi,hj'])
  let g := fun (i j : RowIndex d) =>
    if j = nextRow i then C.atScale M (width i)*w i*A i j else 0
  have hh (i j : RowIndex d) (hj : j ∈ H i) :
      C.atScale M (width i) * w i * A i j = g i j + f i j := by
    have he (l : RowIndex d) : l ≠ nextRow (nextRow l) := by
      intro h
      have : width l = width (nextRow (nextRow l)) := congrArg width h
      rw [width_next,width_next] at this
      linarith
    rcases horizontal_iff.mp hj with rfl|rfl <;> simp [g,f,he]
  simp_rw [Finset.mul_sum]
  calc
    _ = ∑ i ∈ rowSupport d M, ∑ j ∈ H i, (g i j + f i j) :=
      sum_congr rfl fun i _ => sum_congr rfl (hh i)
    _ = ∑ i ∈ rowSupport d M, ((∑ j ∈ H i, g i j)+(∑ j ∈ H i, f j i)) := by
      simp only [sum_add_distrib]
      rw [hs]
    _ = _ := by
      refine sum_congr rfl fun i _ => ?_
      have hn : nextRow i ∈ H i := horizontal_iff.mpr (Or.inl rfl)
      simp only [g,f,sum_ite_eq',ite_eq_left hn,increment,sub_eq_add_neg,add_mul,neg_mul]
      rw [ha (nextRow i) i,mul_neg]

def drift (h v : RowIndex d → ℝ) (i : RowIndex d) :=
  (∑ j ∈ H i, h j) + (∑ j ∈ V i, v j) - 2*(h i+v i)

def linearized (h v p : RowIndex d → ℝ) (a : RowIndex d → RowIndex d → ℝ)
    (i : RowIndex d) :=
  h i * ((∑ j ∈ H i, p j)-2*p i+(∑ j ∈ H i, a i j)) +
    v i * ((∑ j ∈ V i, p j)-2*p i)

theorem transfer (C : Cutoff) (hm : 1 ≤ M) (h v p : RowIndex d → ℝ)
    (a : RowIndex d → RowIndex d → ℝ) (ha : ∀ i j, a i j = -a j i) :
    ∑ i ∈ rowSupport d M,
      C.atScale M (width i) * (linearized h v p a i - drift h v i * p i) =
    ∑ i ∈ rowSupport d M,
      (boundary C M h i * p i + increment C M h i * a i (nextRow i)) := by
  let c := fun i : RowIndex d => C.atScale M (width i)
  have hv (i : RowIndex d) :
      ∑ j ∈ V i, c j*v j = c i * ∑ j ∈ V i, v j := by
    rw [mul_sum]
    exact sum_congr rfl fun j hj => by simp [c,width,(vertical_iff.mp hj).1]
  have he (i : RowIndex d) :
      ∑ j ∈ H i, c j*h j = boundary C M h i + c i * ∑ j ∈ H i, h j := by
    simp only [boundary,c,sub_mul,sum_sub_distrib,mul_sum,sub_add_cancel]
  have hh (i : RowIndex d) :
      c i * (linearized h v p a i - drift h v i * p i) =
      c i*h i * (∑ j ∈ H i, p j) + c i*v i * (∑ j ∈ V i, p j) +
      c i*h i * (∑ j ∈ H i, a i j) -
      c i*((∑ j ∈ H i, h j)+(∑ j ∈ V i, v j))*p i := by
    unfold linearized drift
    ring
  rw [sum_congr rfl (fun i _ => hh i)]
  simp only [sum_sub_distrib,sum_add_distrib]
  rw [reciprocity C hm H H_symm (fun _ _ h => Or.inl h) h p,
    reciprocity C hm V V_symm (fun _ _ h => Or.inr h) v p,flux C hm h a ha]
  rw [←sum_add_distrib,←sum_add_distrib,←sum_sub_distrib,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [hv,he]
  dsimp only [c]
  ring

end RowSum

end Kpz.ThermalPressure
