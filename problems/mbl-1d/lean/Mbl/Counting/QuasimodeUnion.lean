module

public import Mbl.Counting.QuasimodeIntervals

/-!
# Testing a union of charge bins

One closed interval may meet two consecutive bins. Test their union as
a single projection so the motion estimate is paid just once. Passing
from this projection to the squared diagonal entries of individual bins
costs a factor of two by the Cauchy–Schwarz inequality.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting

open Matrix Finset Mbl.TraceBasis Mbl.Memory
open Mbl.Probability.Packet (size)
open Mbl.LateTime (mean mean_finsetSum orbit_continuous)
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {K I J : Type*} [Fintype K] [DecidableEq K] [Fintype I]
    {P : I → Matrix K K ℂ} {H U : Matrix K K ℂ} {E : K → ℝ} {r T : ℝ}

omit [Fintype K] [DecidableEq K] in
private lemma subset_projection [DecidableEq I] (P : I → Matrix K K ℂ) (S : Finset I) :
    grouped P (fun j => decide (j ∈ S)) true = ∑ j ∈ S, P j := by
  simp [grouped]

variable [Nonempty K]

private lemma union_entry (hH : H.IsHermitian) (hp : Projective P)
    (hU : U ∈ unitary (Matrix K K ℂ)) (hT : 0 < T)
    (i : K) (e : ℝ) (S : Finset I) {N : ℕ} (hs : S.card ≤ N) :
    (∑ j ∈ S, sectorProb P U i j) ≤
      size (H *ᵥ U.col i - (e : ℂ) • U.col i) * T / 4 +
        Real.sqrt (N * ∑ j, ‖coords (propagator H (T/2) * U)
          (mean (orbit H (P j)) T) i i‖ ^ 2) := by
  classical
  let f (j : I) := decide (j ∈ S)
  have h := quasimode_entry hH (grouped_projective hp f) hU i e true hT
  have ho : orbit H (grouped P f true) =
      (fun t => ∑ j ∈ S, orbit H (P j) t) := by
    rw [show grouped P f true = _ from subset_projection P S]
    funext t
    simp only [orbit, mixedOrbit, Matrix.mul_sum, Matrix.sum_mul]
  rw [grouped_prob, ho, mean_finsetSum S (f := fun j => orbit H (P j))
    (fun j => orbit_continuous hH _)] at h
  have he : univ.filter (fun j => f j = true) = S := by simp [f]
  rw [he] at h
  refine h.trans (add_le_add le_rfl ?_)
  let a (j : I) := coords (propagator H (T/2) * U) (mean (orbit H (P j)) T) i i
  have hs' := sum_mul_sq_le_sq_mul_sq S (fun _ : I => (1:ℝ)) (fun j => ‖a j‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hs'
  simp only [coords, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
  refine (norm_sum_le S a).trans (Real.le_sqrt_of_sq_le (hs'.trans ?_))
  exact mul_le_mul (by exact_mod_cast hs)
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

variable [Fintype J] [DecidableEq J]

private lemma interval_entry (hH : H.IsHermitian) (hp : Projective P) (m : I → ℝ)
    (hU : U ∈ unitary (Matrix K K ℂ)) (hT : 0 < T) (q : I → J)
    {N : ℕ} (hc : ∀ z : ℝ, ∃ S : Finset J, S.card ≤ N ∧
      ∀ j, z ≤ m j ∧ m j ≤ z+r → q j ∈ S) (i : K) (e : ℝ) :
    max (intervalPeak P m U i r - size (H *ᵥ U.col i - (e : ℂ) • U.col i) * T / 4) 0 ^ 2 ≤
      N * ∑ j, ‖coords (propagator H (T/2) * U)
        (mean (orbit H (grouped P q j)) T) i i‖ ^ 2 := by
  rw [← Real.le_sqrt (le_max_right _ _) (by positivity), max_le_iff, sub_le_iff_le_add']
  refine ⟨ciSup_le fun z => ?_, Real.sqrt_nonneg _⟩
  obtain ⟨S, hs, hh⟩ := hc z
  refine le_trans ?_ (union_entry hH (grouped_projective hp q) hU hT i e S hs)
  let F := univ.filter fun j => z ≤ m j ∧ m j ≤ z+r
  have hq : ∀ j ∈ F, q j ∈ S := fun j hj => hh j (mem_filter.mp hj).2
  rw [intervalProb, ← sum_fiberwise_of_maps_to hq]
  refine sum_le_sum fun b _ => ?_
  rw [grouped_prob]
  exact sum_le_sum_of_subset_of_nonneg
    (fun j hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩)
    (fun j _ _ => sectorProb_nonneg hp U i j)

/-- A column-wise test applicable to any family of charge bins with
bounded multiplicity on intervals of width r. -/
theorem quasimode_union (hH : H.IsHermitian) (hp : Projective P) (m : I → ℝ)
    (hU : U ∈ unitary (Matrix K K ℂ)) (hT : 0 < T) (E : K → ℝ)
    (q : I → J) {N : ℕ} (hd : ∀ i j, q i = q j → |m i - m j| ≤ r)
    (hc : ∀ z : ℝ, ∃ S : Finset J, S.card ≤ N ∧
      ∀ j, z ≤ m j ∧ m j ≤ z+r → q j ∈ S) :
    (∑ i, max (intervalPeak P m U i r -
      size (H *ᵥ U.col i - (E i : ℂ) • U.col i) * T / 4) 0 ^ 2) /
        (Fintype.card K : ℝ) ≤ N * triangular (fun t => inRange P m H t r) T := by
  have hw : propagator H (T/2) * U ∈ unitary (Matrix K K ℂ) :=
    (unitary _).mul_mem (propagator_unitary hH.isSelfAdjoint _) hU
  have hh := (diagonals_average hH (grouped_projective hp q) hw T).trans
    (grouped_inRange hp q H hd hT)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg N))
  rw [← mul_div_assoc, Finset.mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ =>
    interval_entry hH hp m hU hT q hc i (E i)) (by positivity)

end Mbl.Counting
