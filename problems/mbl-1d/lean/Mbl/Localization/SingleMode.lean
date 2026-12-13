module

public import Mbl.Localization.ProjectionError
public import Mbl.Localization.ModeAlignment

/-!
# Persistence of one concentrated eigenvector

Suppose the old operator is an exact restriction and the new couplings
from the old sites have bounded Euclidean row norms. If both volumes
have a mode concentrated at the same site, their distance is controlled
by the new mode's exterior tail and the old level spacing. No condition
on the larger spectrum enters this estimate.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Finset

namespace Extension

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {H : Matrix I I ℝ} {G : Matrix J J ℝ} {e : I ↪ J} {S : Finset I} {i a : I}
    {b : J} {Λ δ κ : ℝ}

theorem Boundary.source_tail (h : Boundary e H G S Λ) (hΛ : 0 ≤ Λ) (hΛ' : Λ ≤ 1)
    (hres : ∀ i j, G (e i) (e j) = H i j) {v : J → ℝ}
    (ht : ∑ j ∈ outside e, |v j| ≤ δ) {i : I} (hi : i ∈ S) :
    |v ⬝ᵥ changeRow e H G i| ≤ δ := by
  have he : v ⬝ᵥ changeRow e H G i =
      ∑ j ∈ outside e, v j * changeRow e H G i j := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j hj hn => ?_
    have he : j ∈ Finset.univ.image e := by
      by_contra hne
      exact hn (Finset.mem_sdiff.mpr ⟨hj, hne⟩)
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
    rw [changeRow, Pi.sub_apply, insertVec_self, hres]
    simp
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ ht)
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul]
  have hj := le_of_sq_le_sq ((Finset.single_le_sum (fun k _ => sq_nonneg
    ‖changeRow e H G i k‖) (Finset.mem_univ j)).trans (h.bound i hi)) hΛ
  rw [Real.norm_eq_abs] at hj
  exact mul_le_of_le_one_right (abs_nonneg _) (hj.trans hΛ')

variable (U : Modes H) (V : Modes G)

theorem crossing_tail (h : Boundary e H G S Λ) (hh : H.IsHermitian)
    (hΛ : 0 ≤ Λ) (hΛ' : Λ ≤ 1) (hres : ∀ i j, G (e i) (e j) = H i j)
    (ht : ∑ j ∈ outside e, |V.entry b j| ≤ δ) (c : I) :
    |V.energy b - U.energy c| * |cross e U (realFrame V) c b| ≤ Fintype.card I * δ := by
  have hδ : 0 ≤ δ := le_trans (by positivity) ht
  have hh' := crossing_bound U (realFrame V) h hh c b
  simp only [realFrame, Real.norm_eq_abs] at hh'
  refine hh'.trans ?_
  calc
    _ ≤ ∑ _j ∈ S, δ := Finset.sum_le_sum fun j hj =>
      (mul_le_of_le_one_left (abs_nonneg _) (U.abs_entry_le_one c j)).trans
        (h.source_tail hΛ hΛ' hres ht hj)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ S) hδ

/-- Bound a single off-target coefficient without using spacing in the
larger system. -/
theorem other_mode (h : Boundary e H G S Λ) (hh : H.IsHermitian)
    (hΛ : 0 ≤ Λ) (hΛ' : Λ ≤ 1) (hres : ∀ i j, G (e i) (e j) = H i j)
    (ht : ∑ j ∈ outside e, |V.entry b j| ≤ δ) (hκ : 0 < κ) (hs : Separated U κ)
    (ha : 1 / 8 ≤ cross e U (realFrame V) a b) {c : I} (hc : c ≠ a) :
    |cross e U (realFrame V) c b| ≤ 9 * (Fintype.card I * δ) / κ := by
  have hz := crossing_tail U V h hh hΛ hΛ' hres ht
  have hea : |V.energy b - U.energy a| ≤ 8 * (Fintype.card I * δ) := by
    have hm := mul_le_mul_of_nonneg_left (ha.trans (le_abs_self _))
      (abs_nonneg (V.energy b - U.energy a))
    linarith [hm.trans (hz a)]
  have he := (hs a c hc.symm).trans (abs_sub_le _ (V.energy b) _)
  rw [abs_sub_comm (U.energy a) (V.energy b)] at he
  rw [le_div_iff₀ hκ, mul_comm]
  refine (mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans ?_
  rw [add_mul]
  exact (add_le_add ((mul_le_of_le_one_right (abs_nonneg _)
    (cross_abs e U V c b)).trans hea) (hz c)).trans_eq (by ring)

/-- Norm allowance for the difference from the old mode. -/
def modeCost (n : ℕ) (κ δ : ℝ) := 2 * (δ + n * (9 * ((n : ℝ) * δ) / κ))

theorem single_mode (h : Boundary e H G S Λ) (hh : H.IsHermitian)
    (hΛ : 0 ≤ Λ) (hΛ' : Λ ≤ 1) (hres : ∀ i j, G (e i) (e j) = H i j)
    (ht : ∑ j ∈ outside e, |V.entry b j| ≤ δ) (hκ : 0 < κ) (hs : Separated U κ)
    (ha : 1 / 8 ≤ cross e U (realFrame V) a b) :
    ∑ j, (insertVec e (U.entry a) j - V.entry b j) ^ 2 ≤
      modeCost (Fintype.card I) κ δ ^ 2 := by
  have hδ : 0 ≤ δ := le_trans (by positivity) ht
  apply projection_distance e U V (by linarith) ht
  refine (Finset.sum_le_sum fun c hc =>
    other_mode U V h hh hΛ hΛ' hres ht hκ hs ha (Finset.mem_erase.mp hc).1).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast Finset.card_le_univ (Finset.univ.erase a)) (by positivity)

/-- The modes selected by concentration in two volumes have a common
orientation. Their distance needs only the exterior tail in the larger
volume and the gap in the smaller one. -/
theorem oriented_mode (h : Boundary e H G S Λ) (hh : H.IsHermitian)
    (hΛ : 0 ≤ Λ) (hΛ' : Λ ≤ 1) (hres : ∀ i j, G (e i) (e j) = H i j)
    (ht : ∑ j ∈ outside e, |V.oriented (e i) j| ≤ δ) (hκ : 0 < κ) (hs : Separated U κ)
    (hu : U.leakage i ≤ 1 / 8) (hv : V.leakage (e i) ≤ 1 / 8) :
    ∑ j, (insertVec e (U.oriented i) j - V.oriented (e i) j) ^ 2 ≤
      modeCost (Fintype.card I) κ δ ^ 2 :=
  single_mode (U.align i) (V.align (e i)) h hh hΛ hΛ' hres ht hκ hs
    (oriented_overlap U V e hu hv)

end Extension

end Mbl.Localization
