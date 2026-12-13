module

public import Mbl.Localization.ProtectedPair

/-!
# Restricting a sampled line operator to a finite core

For a nearest-neighbor background, the only rows in the core changed
by the larger system are at its contacts. Their Euclidean norm changes
by at most the hopping bound. This verifies the assumptions of the
extension theorem for physical restrictions of a lattice operator.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Finset

namespace Extension

variable {A : Matrix ℤ ℤ ℝ} {S T : Finset ℤ} {i k : ℤ} {g : ℝ}

/-- Inclusion of the configurations of a smaller one-particle region. -/
def inclusion (hst : S ⊆ T) : S ↪ T where
  toFun j := ⟨j, hst j.property⟩
  inj' _ _ h := Subtype.ext (congrArg (fun z : T => (z : ℤ)) h)

theorem changeRow_sampled (hst : S ⊆ T) (A : Matrix ℤ ℤ ℝ) (x : ℤ → ℝ)
    (j : S) (l : T) :
    changeRow (inclusion hst) (sampled A S x) (sampled A T x) j l =
      if (l : ℤ) ∈ S then 0 else slice A T (inclusion hst j) l := by
  by_cases hl : (l : ℤ) ∈ S
  · let u : S := ⟨l, hl⟩
    have he : l = inclusion hst u := Subtype.ext rfl
    rw [ite_eq_left hl, he, changeRow, Pi.sub_apply, insertVec_self]
    simp only [sampled, Matrix.add_apply, Matrix.diagonal_apply,
      (inclusion hst).injective.eq_iff, RCLike.ofReal_real_eq_id, id_eq]
    exact sub_self _
  · have hn : l ∉ Set.range (inclusion hst) := by
      rintro ⟨k, rfl⟩
      exact hl k.property
    have hne : inclusion hst j ≠ l := fun h => hn ⟨j, h⟩
    rw [ite_eq_right hl, changeRow, Pi.sub_apply, insertVec_zero _ _ hn, sub_zero,
      sampled, Matrix.add_apply, Matrix.diagonal_apply_ne _ hne, add_zero]

theorem Background.row_change (ha : Background A g) (hg : 0 ≤ g) (hst : S ⊆ T)
    (x : ℤ → ℝ) (j : S) :
    ∑ l, ‖changeRow (inclusion hst) (sampled A S x) (sampled A T x) j l‖ ^ 2 ≤ g ^ 2 := by
  refine (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)).trans ?_
  apply pow_le_pow_left₀ (by positivity)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (inclusion hst j)), changeRow_sampled,
    ite_eq_left (show ((inclusion hst j : T) : ℤ) ∈ S from j.property), norm_zero, zero_add]
  refine le_trans ?_ (ha.hopping hg T (inclusion hst j))
  refine Finset.sum_le_sum fun l _ => ?_
  rw [changeRow_sampled, Real.norm_eq_abs]
  split
  · exact (abs_zero.le.trans (abs_nonneg _))
  · exact le_rfl

theorem Background.slice_boundary (ha : Background A g) (hg : 0 ≤ g) (hst : S ⊆ T)
    (hc : T ∩ neighborhood i k ⊆ S) (x : ℤ → ℝ) :
    Boundary (inclusion hst) (sampled A S x) (sampled A T x) (remoteSites S i k) g := by
  refine ⟨?_, fun j _ => ha.row_change hg hst x j⟩
  intro j hj
  funext l
  rw [changeRow_sampled, Pi.zero_apply]
  split
  · exact rfl
  · next hl =>
    by_contra he
    have hd := ha.path_slice T (inclusion hst j) l he
    apply hl
    refine hc (Finset.mem_inter.mpr ⟨l.prop, ?_⟩)
    change distance id (j : ℤ) (l : ℤ) ≤ 1 at hd
    rw [mem_remote] at hj
    simp only [distance, id_eq, span] at hd hj
    rw [neighborhood, Finset.mem_Icc, span]
    omega

end Extension

end Mbl.Localization
