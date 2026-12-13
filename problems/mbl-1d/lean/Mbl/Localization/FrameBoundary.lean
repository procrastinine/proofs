module

public import Mbl.Localization.ModeOverlap

/-!
# How a boundary change mixes old modes

The change to a row is the new row minus the old row extended by zero.
Its projection on the new eigenbasis gives the exact residual in the
eigenvalue equation for the old modes. Parseval's identity allows the
dimension of the enlarged system to be arbitrary.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Finset

namespace Extension

variable {I J 𝕜 : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [RCLike 𝕜] {H : Matrix I I ℝ} {G : Matrix J J 𝕜} {S : Finset I} {Λ : ℝ}

/-- Change of the old row after embedding in the larger space. -/
def changeRow (e : I ↪ J) (H : Matrix I I ℝ) (G : Matrix J J 𝕜) (i : I) :=
  G (e i) - insertVec e (H i)

/-- Only contact rows may change, by a prescribed Euclidean norm.
There is no condition on the block of additional sites. -/
structure Boundary (e : I ↪ J) (H : Matrix I I ℝ) (G : Matrix J J 𝕜)
    (S : Finset I) (Λ : ℝ) : Prop where
  fixed : ∀ i ∉ S, changeRow e H G i = 0
  bound : ∀ i ∈ S, ∑ j, ‖changeRow e H G i j‖ ^ 2 ≤ Λ ^ 2

variable {e : I ↪ J} (U : Modes H) (V : Frame G)

omit [DecidableEq J] in
theorem old_eigen (hh : H.IsHermitian) (a i : I) :
    ∑ k, (U.entry a k : 𝕜) * (H k i : 𝕜) = (U.energy a : 𝕜) * (U.entry a i : 𝕜) := by
  have he := congrFun (U.eigen a) i
  change (∑ k, H i k * U.entry a k) = U.energy a * U.entry a i at he
  rw [← RCLike.ofReal_mul, ← he, RCLike.ofReal_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [hh.isSymm.apply i k, RCLike.ofReal_mul, mul_comm]

theorem old_action (e : I ↪ J) (hh : H.IsHermitian) (a : I) (b : J) :
    (U.energy a : 𝕜) * cross e U V a b =
      ∑ i, (U.entry a i : 𝕜) * (V.entry b ⬝ᵥ insertVec e (H i)) := by
  simp only [cross, insertVec_dot, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm (s := Finset.univ) (f := fun i k =>
    ↑(U.entry a i) * (H i k : 𝕜) * V.entry b (e k))]
  simp only [← Finset.sum_mul, old_eigen U hh]

omit [DecidableEq J] in
theorem new_action (e : I ↪ J) (a : I) (b : J) :
    (V.energy b : 𝕜) * cross e U V a b =
      ∑ i, (U.entry a i : 𝕜) * (V.entry b ⬝ᵥ G (e i)) := by
  rw [cross, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : G (e i) ⬝ᵥ V.entry b = (V.energy b : 𝕜) * V.entry b (e i) := by
    rw [← RCLike.real_smul_eq_coe_mul]
    exact congrFun (V.eigen b) (e i)
  rw [dotProduct_comm, he, mul_left_comm]

/-- The eigenvalue difference times an overlap is exactly the
contribution of the modified rows. -/
theorem crossing_identity (h : Boundary e H G S Λ) (hh : H.IsHermitian) (a : I) (b : J) :
    ((V.energy b - U.energy a : ℝ) : 𝕜) * cross e U V a b =
      ∑ i ∈ S, (U.entry a i : 𝕜) * (V.entry b ⬝ᵥ changeRow e H G i) := by
  rw [RCLike.ofReal_sub, sub_mul, new_action U V, old_action U V e hh]
  simp only [← Finset.sum_sub_distrib, ← mul_sub, ← dotProduct_sub]
  symm
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
    rw [h.fixed i hi, dotProduct_zero, mul_zero]

theorem crossing_bound (h : Boundary e H G S Λ) (hh : H.IsHermitian) (a : I) (b : J) :
    |V.energy b - U.energy a| * ‖cross e U V a b‖ ≤
      ∑ i ∈ S, |U.entry a i| * ‖V.entry b ⬝ᵥ changeRow e H G i‖ := by
  rw [← RCLike.norm_ofReal (K := 𝕜), ← norm_mul, crossing_identity U V h hh]
  exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => by
    rw [norm_mul, RCLike.norm_ofReal])

/-- A contact row overlapped with another mode costs at most its
Euclidean norm, independently of the number of new levels. -/
theorem source_bound (h : Boundary e H G S Λ) (hΛ : 0 ≤ Λ) {i : I} (hi : i ∈ S) (c : I) :
    ∑ b, ‖V.entry b ⬝ᵥ changeRow e H G i‖ * ‖cross e U V c b‖ ≤ Λ := by
  have ht := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun b => ‖V.entry b ⬝ᵥ changeRow e H G i‖) (fun b => ‖cross e U V c b‖)
  rw [V.parseval, cross_sq, mul_one] at ht
  exact le_of_sq_le_sq (ht.trans (h.bound _ hi)) hΛ

end Extension

end Mbl.Localization
