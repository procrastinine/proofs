module

public import Quench.Potts.Columns.Summable

/-!
# Writing a compatible Fourier coefficient on a centred interval of integers
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Spatial

open MeasureTheory Real Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {β F G : ℝ} {f g : C → ℝ} {n N j : ℕ}

def included (N : ℕ) (j : ℤ) : Prop := -(N:ℤ) ≤ 2*j ∧ 2*j < N

def cutMode (e β : ℝ) (f : C → ℝ) (k : ℤ) (N : ℕ) (j : ℤ) :=
  if included N j then (timeMode e β f k j.natAbs N).re else 0

omit [Nonempty C] in
theorem included_abs {j : ℤ} (hj : included N j) : 2*j.natAbs ≤ N := by
  unfold included at hj
  omega

omit [Nonempty C] in
theorem included_of_abs {j : ℤ} (hj : 2*j.natAbs < N) : included N j := by
  unfold included
  omega

omit [Nonempty C] in
theorem cut_absent {j : ℤ} (hj : ¬included N j) (e β : ℝ) (f : C → ℝ) (k : ℤ) :
    cutMode e β f k N j = 0 := ite_eq_right hj

omit [Nonempty C] in
theorem cut_sum (e β : ℝ) (f : C → ℝ) (p : ℝ) (k : ℤ) (N : ℕ) :
    Summable (fun j : ℤ => cos (p*j)*cutMode e β f k N j) := by
  refine summable_of_ne_finset_zero (s := Icc (-(N:ℤ)) (N:ℤ)) fun j hj => ?_
  rw [cut_absent (by rw [mem_Icc] at hj; unfold included;omega),mul_zero]

omit [Nonempty C] in
theorem cut_left (e β : ℝ) (f : C → ℝ) (p : ℝ) (k : ℤ) (N : ℕ) :
    (∑' j : ℕ, cos (p*(j:ℤ)) * cutMode e β f k N j) =
      ∑ j ∈ range ((N+1)/2), cos (p*j) * (timeMode e β f k j N).re := by
  rw [tsum_eq_sum (s := range ((N+1)/2))]
  · refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    simp only [cutMode,ite_eq_left (show included N (j:ℤ) by unfold included;omega),
      Int.cast_natCast,Int.natAbs_natCast]
  intro j hj
  rw [mem_range] at hj
  rw [cut_absent (by unfold included;omega),mul_zero]

omit [Nonempty C] in
theorem cut_right (e β : ℝ) (f : C → ℝ) (p : ℝ) (k : ℤ) (N : ℕ) :
    (∑' j : ℕ, cos (p*((-((j:ℤ)+1):ℤ):ℝ)) * cutMode e β f k N (-((j:ℤ)+1))) =
      ∑ j ∈ range (N/2), cos (p*(j+1:ℕ)) * (timeMode e β f k (j+1) N).re := by
  rw [tsum_eq_sum (s := range (N/2))]
  · refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    have hu : included N (-((j:ℤ)+1)) := by unfold included;omega
    simp only [cutMode,ite_eq_left hu, Int.natAbs_neg,
      Int.natAbs_add_of_nonneg (Int.natCast_nonneg _) zero_le_one, Int.natAbs_one,
      Int.natAbs_natCast,Int.cast_neg,Int.cast_add,Int.cast_one,Int.cast_natCast,
      Nat.cast_add,Nat.cast_one,mul_neg,Real.cos_neg]
  intro j hj
  rw [mem_range] at hj
  rw [cut_absent (by unfold included;omega),mul_zero]

theorem centre (hβ : 0 ≤ β) (e : ℝ) (f : C → ℝ) {p : ℝ}
    (hp : ∃ l : ℤ, p*N = 2*π*l) (k : ℤ) :
    ringCoefficient e β f p k N = ∑' j : ℤ, cos (p*j)*cutMode e β f k N j := by
  have h := cut_sum e β f p k N
  rw [split_ring hβ e f hp,tsum_of_nat_of_neg_add_one
    (f := fun j : ℤ => cos (p*j) * cutMode e β f k N j)
    (h.comp_injective (show Function.Injective (fun j : ℕ => (j:ℤ)) from Int.ofNat_injective))
    (h.comp_injective (show Function.Injective (fun n : ℕ => -((n:ℤ)+1)) from
      fun i j he => by dsimp at he;omega)),cut_left,cut_right]

end Quench.Potts.Spatial
end
