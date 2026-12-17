import Kpz.YangianEnergy.Probe
import Kpz.ThermalState.MarkEstimate

/-!
# Polynomial bounds on the seam flux and the local current

These estimates are used only next to an exponentially small
correction. The boost identity controls the seam flux by extensive
operators. For the current at one cut, compare with the spatial
average by integrating the continuity equation on an arc.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast

namespace Kpz.Yangian

open Kpz.ThermalState Kpz.ThermalHierarchy

open scoped Matrix.Norms.L2Operator

namespace Periodic

variable {d L : ℕ} [NeZero d] [NeZero L]

omit [NeZero d] in
theorem saw_norm (hL : 4 ≤ L) (h : Two d) (j : Fin L) :
    ‖saw hL h j‖ ≤ 2 * ‖h‖ * L^2 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  have hb (i : Fin (n+1)) : ‖ramp j i • link hL h i‖ ≤ (2 * ((n+1:ℕ):ℝ)) * ‖h‖ := by
    rw [norm_smul]
    refine mul_le_mul ?_ (link_norm hL h i) (norm_nonneg _) (by positivity)
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_natCast, Complex.norm_natCast, two_mul]
    exact add_le_add (by exact_mod_cast i.isLt.le) (by exact_mod_cast j.isLt.le)
  refine (norm_sum_le_of_le _ (fun i _ => hb i)).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

omit [NeZero d] in
lemma point_norm {J : Fin L → ChainOp d L} (i : Fin L)
    {K : ℝ} (hk : ∀ j, ‖J i - J j‖ ≤ K) :
    ‖J i‖ ≤ ‖∑ j, J j‖ + K := by
  have h₁ := norm_sum_le_of_le univ (fun j _ => hk j)
  rw [sum_sub_distrib, sum_const, sum_const, card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ L (J i), nsmul_eq_mul] at h₁
  have h₂ := norm_le_norm_sub_add ((L:ℂ) • J i) (∑ j, J j)
  rw [norm_smul, Complex.norm_natCast] at h₂
  have ht : 1 ≤ (L:ℝ) := by exact_mod_cast NeZero.pos L
  apply le_of_mul_le_mul_left _ (show 0 < (L:ℝ) by positivity)
  rw [mul_add, add_comm]
  exact h₂.trans (add_le_add h₁ (le_mul_of_one_le_left (norm_nonneg _) ht))

omit [NeZero d] [NeZero L] in
lemma spinDeriv_norm (H X : ChainOp d L) : ‖spinDeriv H X‖ ≤ 2 * ‖H‖ * ‖X‖ := by
  rw [spinDeriv, norm_smul, Complex.norm_I, one_mul]
  exact norm_comm_le H X

theorem cut_norm {F : Fin L → ChainOp d L} {q : One d}
    (hc : ∀ i, Commute (F i) (charge q)) (j : Fin L) :
    ‖cutCurrent F q j‖ ≤ ‖totalCurrent F q‖ +
      4 * ‖∑ i, F i‖ * (‖q‖ * L) := by
  let J := cutCurrent F q
  have he (k : Fin L) :
      ‖J (-1) - J k‖ ≤ 2 * ‖∑ i, F i‖ * (‖q‖ * L) := by
    unfold J
    rw [← arc_continuity hc]
    have h := spinDeriv_norm (∑ i, F i) (arcSpin 0 k q)
    rw [spinDeriv, ← ad_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Block.norm_loc_sum q (arc 0 k)) (by positivity))
  change ‖J j‖ ≤ ‖∑ i, J i‖ + _
  refine point_norm (J := J) j fun k => ?_
  have hx := norm_sub_le_norm_sub_add_norm_sub (J j) (J (-1)) (J k)
  rw [norm_sub_rev (J j) (J (-1))] at hx
  exact (hx.trans (add_le_add (he j) (he k))).trans_eq (by ring)

end Periodic

open Periodic Cells

namespace Cells

lemma reindex_norm {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (X : Mat ι) : ‖reindex e e X‖ = ‖X‖ := by
  refine le_antisymm (reindex_norm_le e X) ?_
  have he := reindex_norm_le e.symm (reindex e e X)
  have h : reindex e.symm e.symm (reindex e e X) = X := by ext; simp
  rw [h] at he
  exact he

end Cells

end Kpz.Yangian
