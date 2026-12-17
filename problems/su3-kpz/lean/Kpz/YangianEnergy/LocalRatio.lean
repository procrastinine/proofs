import Kpz.YangianEnergy.OpenCut

/-!
# A local replacement for the Gibbs correction at the seam

At radius p the correction acts on the first and last p sites
only. Its approximation error is geometric, uniformly over bonds
in a bounded set. The inverse partition-function ratio has the
same volume-independent bound as the reverse correction.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Yangian Kpz.ThermalState
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.Yangian.Periodic

namespace Seam

open Amplification

variable {n d p : ℕ} [NeZero d] {h : Two d} (hL : 4 ≤ n+1)

def endsOnly (p : ℕ) (X : Obs d (n+1)) :=
  Avoid (fun i => p ≤ i.val ∧ i.val < n+1-p) X

omit [NeZero d] in
lemma end_link (h : Two d) {i : Fin (n+1)} (hi : i ∈ front n p) :
    endsOnly p (link hL h i) := by
  rw [mem_front, distance] at hi
  intro k hk a b
  have h₁ : k ≠ i := by rintro rfl; omega
  have h₂ : k ≠ i+1 := by
    intro e
    subst k
    rw [Fin.val_add_one] at hk
    split at hk
    · subst i
      simp only [Fin.val_last] at hi
      omega
    · omega
  rw [siteMU_E]
  exact (loc_pair _ h₁ h₂ _ _).symm.eq

def adjustment (h : Two d) (β : ℝ) (p : ℕ) : Obs d (n+1) :=
  weight (partialEnergy (unwrapped hL h) p) (-β) * weight (partialEnergy (link hL h) p) β

omit [NeZero d] in
theorem adjustment_local (h : Two d) (β : ℝ) (p : ℕ) :
    endsOnly p (adjustment hL h β p) := by
  have h₁ : endsOnly p (partialEnergy (link hL h) p) :=
    Avoid.sum _ _ fun _ hi => end_link hL h hi
  have h₂ : endsOnly p (partialEnergy (unwrapped hL h) p) := by
    refine Avoid.sum _ _ fun i hi => ?_
    unfold unwrapped
    split
    · exact Avoid.zero
    · exact end_link hL h hi
  exact Avoid.mul (Avoid.boltzmann h₂ _) (Avoid.boltzmann h₁ _)

omit [NeZero d] in
lemma adjust_corner (h : Two d) (β : ℝ) (p : ℕ) :
    imaginary (direct (window (unwrapped hL h) (link hL h) (-β) p))
      1 (corner (1 : Obs d (n+1))) = corner (adjustment hL h β p) := by
  rw [imaginary_corner, Matrix.mul_one]
  simp only [window, Bool.false_eq_true, ite_false, ite_true, adjustment, weight,
    ← smul_neg, neg_smul, one_smul, neg_neg]

lemma adjustment_full (hh : hᴴ = h) (β : ℝ) :
    adjustment hL h β (n+1) =
      weight (bondEnergy (openBond hh) (univ : Finset (Fin n))) (-β) *
        weight (hamiltonian hL h) β := by
  rw [adjustment, partial_full, partial_full, open_sum hL hh, hamiltonian]

theorem adjustment_estimate (h : Two d) {K : ℝ} (hk : ‖h‖ ≤ K) (β : ℝ)
    (hp : p ≤ n+1) :
    ‖adjustment hL h β p‖ ≤ factor K β ∧
    ‖adjustment hL h β (n+1) - adjustment hL h β p‖ ≤ factor K β * (1/2)^p := by
  have hm : ∀ i, i ≠ Fin.last n → unwrapped hL h i = link hL h i :=
    fun _ hi => ite_eq_right hi
  have he := ratio_layers _ _ (-β) ((norm_nonneg _).trans hk)
    (unwrap_band hL h) (link_band hL h h) (fun i => (unwrap_norm hL h i).trans hk)
    (fun i => (link_norm hL h i).trans hk) hm
  have hz : window (unwrapped hL h) (link hL h) (-β) 0 = 0 := by
    funext b
    rw [window, partial_zero, smul_zero, Pi.zero_apply]
  have hb := he.bounded p
  have ht := he.truncation hp
  rw [hz, map_zero, norm_zero, mul_zero, zero_add, adjust_corner, corner_norm, corner_norm,
    norm_one, one_mul, abs_neg] at hb
  rw [hz, map_zero, norm_zero, mul_zero, zero_add, adjust_corner, adjust_corner,
    corner_sub, corner_norm, corner_norm, norm_one, one_mul, abs_neg] at ht
  refine ⟨hb, ht.trans ?_⟩
  unfold factor
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_mul_of_one_le_left
  · positivity
  · norm_num

omit [NeZero d] in
lemma adjustment_identity {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H O : Mat ι} (hh : Hᴴ = H) (ho : Oᴴ = O) (A : Mat ι) (β : ℝ) :
    gibbs H β A - gibbs O β A = gibbs H β (weight H (-β) * weight O β) *
      connected O β (weight O (-β) * weight H β) A := by
  rw [connected, gibbs, gibbs, gibbs, gibbs, gibbs, ← mul_assoc (weight H β),
    ← mul_assoc (weight O β), ← mul_assoc (weight O β), weight_mul_neg, weight_mul_neg,
    one_mul, one_mul]
  rw [← partition, ← partition]
  have hp := partition_ne_zero H β hh
  have hq := partition_ne_zero O β ho
  field_simp

theorem seam_cost (hh : hᴴ = h) {K β : ℝ} (hk : ‖h‖ ≤ K) (A : Obs d (n+1)) :
    ‖gibbs (hamiltonian hL h) β A -
      gibbs (bondEnergy (openBond hh) (univ : Finset (Fin n))) β A‖ ≤
      factor K β * ‖connected (bondEnergy (openBond hh) (univ : Finset (Fin n))) β
        (adjustment hL h β (n+1)) A‖ := by
  have hh' := hamiltonian_star hL hh
  have ho := bondEnergy_herm (openBond hh) (univ : Finset (Fin n))
  rw [adjustment_identity hh' ho, norm_mul, adjustment_full hL hh]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (norm_gibbs_le _ _ _ hh').trans ?_
  rw [← open_sum hL hh]
  have he := ratio _ _ (-β) ((norm_nonneg _).trans hk) (link_band hL h h)
    (unwrap_band hL h) (fun i => (link_norm hL h i).trans hk)
    (fun i => (unwrap_norm hL h i).trans hk) (fun i hi => (ite_eq_right hi).symm)
  rw [neg_neg, factor, abs_neg] at he
  exact he

end Seam

end Kpz.Yangian.Periodic
