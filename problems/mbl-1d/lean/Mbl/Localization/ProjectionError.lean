module

public import Mbl.Localization.Mixing
public import Mbl.Localization.Comparison

/-!
# Distance from a single old mode

For a normalized new mode the squared norm missing from one old
coordinate is exactly the sum of the squared norm on exterior sites and
the squared overlaps with all other old modes. This identity bounds
the distance of the vectors after extending the old mode by zero.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Finset

namespace Extension

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

/-- The sites added by an enlargement. -/
def outside (e : I ↪ J) := Finset.univ \ Finset.univ.image e

theorem insert_norm (e : I ↪ J) (u : I → ℝ) :
    ∑ j, (insertVec e u j : ℝ) ^ 2 = ∑ i, u i ^ 2 := by
  classical
  symm
  exact Fintype.sum_of_injective e e.injective _ _
    (fun j hj => by rw [insertVec_zero e _ hj]; norm_num)
    (fun i => by rw [insertVec_self]; rfl)

theorem insert_dot (e : I ↪ J) (u : I → ℝ) (v : J → ℝ) :
    ∑ j, (insertVec e u j : ℝ) * v j = ∑ i, u i * v (e i) := by
  classical
  change insertVec e u ⬝ᵥ v = _
  rw [dotProduct_comm, insertVec_dot]
  rfl

variable [DecidableEq I] {H : Matrix I I ℝ} {G : Matrix J J ℝ}
    (e : I ↪ J) (U : Modes H) (V : Modes G)

/-- The norm of the new vector restricted to the old sites, computed
in the basis of old modes. -/
theorem cross_column (b : J) :
    ∑ a, cross e U (realFrame V) a b ^ 2 =
      1 - ∑ j ∈ outside e, V.entry b j ^ 2 := by
  have ht : (∑ a, cross e U (realFrame V) a b ^ 2) = ∑ i, V.entry b (e i) ^ 2 :=
    U.parseval (fun i => V.entry b (e i))
  rw [ht, outside, Finset.sum_sdiff_eq_sub (Finset.subset_univ _), V.row_sum,
    sub_sub_cancel, Finset.sum_image e.injective.injOn]

theorem cross_abs (a : I) (b : J) : |cross e U (realFrame V) a b| ≤ 1 := by
  have ht := (Finset.single_le_sum (fun j _ => sq_nonneg ‖cross e U (realFrame V) a j‖)
    (Finset.mem_univ b)).trans_eq (cross_sq e U (realFrame V) a)
  rw [Real.norm_eq_abs] at ht
  exact le_of_sq_le_sq (ht.trans_eq (one_pow 2).symm) zero_le_one

theorem insert_dist (a : I) (b : J) :
    ∑ j, (insertVec e (U.entry a) j - V.entry b j) ^ 2 =
      2 - 2 * cross e U (realFrame V) a b := by
  have ht := signed_sq ((insert_norm e _).trans (U.row_sum a)) (V.row_sum b) (one_mul 1)
  rw [one_smul, insert_dot, mul_one] at ht
  exact ht

/-- With the relative sign chosen so the overlap is positive, the two
error terms control the full Euclidean distance. -/
theorem projection_distance {a : I} {b : J} (hp : 0 ≤ cross e U (realFrame V) a b)
    {r t : ℝ} (hr : ∑ j ∈ outside e, |V.entry b j| ≤ r)
    (ht : ∑ c ∈ Finset.univ.erase a, |cross e U (realFrame V) c b| ≤ t) :
    ∑ j, (insertVec e (U.entry a) j - V.entry b j) ^ 2 ≤ (2 * (r + t)) ^ 2 := by
  have hr' : 0 ≤ r := le_trans (by positivity) hr
  have ht' : 0 ≤ t := le_trans (by positivity) ht
  have hr2 := (Finset.sum_sq_le_sq_sum_of_nonneg (s := outside e)
    (fun j _ => abs_nonneg (V.entry b j))).trans (pow_le_pow_left₀ (by positivity) hr 2)
  have ht2 := (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ.erase a)
    (fun c _ => abs_nonneg (cross e U (realFrame V) c b))).trans
      (pow_le_pow_left₀ (by positivity) ht 2)
  simp only [sq_abs] at hr2 ht2
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ a), cross_column] at ht2
  have hle := (le_abs_self _).trans (cross_abs e U V a b)
  rw [insert_dist e U V a b]
  nlinarith [mul_le_of_le_one_right hp hle, mul_nonneg hr' ht']

end Extension

end Mbl.Localization
