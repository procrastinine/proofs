module

public import Quench.Local.FourSite
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-!
# Strict contraction from a thermal plateau

A compact transfer on the complement of a stationary ray is strictly
contractive if powers of its square modulus decorrelate in Cesàro average
on a dense set. Applying this to each type controls every nonperiodic
exterior, without any hypothesis that the transfers commute.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.LocalQuench

open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "Op" => H →L[ℂ] H

/-- Even powers of the alternating bond give these squared norms after
subtracting the constant ray. -/
def plateau (L : Op) (g : H) (n : ℕ) : ℝ :=
  (∑ j ∈ range n, ‖((star L * L) ^ j) g‖ ^ 2) / (n : ℝ)

private theorem plateau_lower (L : Op) {v : H} {z : ℂ}
    (hv : (star L * L) v = z • v) (hz : 1 ≤ ‖z‖) (g : H) {n : ℕ} (hn : 0 < n) :
    ‖inner ℂ v g‖ ^ 2 ≤ ‖v‖ ^ 2 * plateau L g n := by
  let T := star L * L
  have he : ∀ j : ℕ, ‖inner ℂ v g‖ ≤ ‖inner ℂ v ((T ^ j) g)‖ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have ht : adjoint T = T := by rw [← star_eq_adjoint, show star T = T from
        IsSelfAdjoint.star_mul_self L]
      rw [pow_succ', mul_apply_eq_comp, ← adjoint_inner_left, ht]
      change ‖inner ℂ v g‖ ≤ ‖inner ℂ ((star L * L) v) ((T ^ j) g)‖
      rw [hv, inner_smul_left, norm_mul, Complex.norm_conj]
      exact ih.trans (le_mul_of_one_le_left (norm_nonneg _) hz)
  have hsum : ∑ _ ∈ range n, ‖inner ℂ v g‖ ^ 2 ≤
      ∑ j ∈ range n, ‖v‖ ^ 2 * ‖((star L * L) ^ j) g‖ ^ 2 := by
    refine sum_le_sum fun j _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((he j).trans (norm_inner_le_norm _ _)) _
  simp only [sum_const, card_range, nsmul_eq_mul, ← mul_sum] at hsum
  rw [plateau, ← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.mpr hn), mul_comm]
  exact hsum

/-- The compactness assumption promotes a pointwise Cesàro test to a strict
operator norm estimate. -/
theorem strict_of_plateau [Nontrivial H] (L : Op) (hc : IsCompactOperator L)
    {S : Set H} (hd : Dense S)
    (ha : ∀ g ∈ S, Tendsto (plateau L g) atTop (𝓝 0)) : ‖L‖ < 1 := by
  by_contra! h
  obtain ⟨z, hz, he⟩ := spectrum.exists_nnNorm_eq_spectralRadius (star L * L)
  have hz' : 1 ≤ ‖z‖ := by
    have ht := congrArg ENNReal.toReal he
    rw [ENNReal.coe_toReal, CStarAlgebra.toReal_spectralRadius_star_mul_self_eq_norm_sq] at ht
    exact (one_le_pow₀ h).trans_eq ht.symm
  have hz0 : z ≠ 0 := by
    intro e
    simp [e] at hz'
    exact one_pos.not_ge hz'
  have hK : IsCompactOperator (star L * L : Op) := hc.clm_comp (star L)
  obtain ⟨v, hv⟩ := ((hK.hasEigenvalue_iff_mem_spectrum hz0).mpr hz).exists_hasEigenvector
  have hopen : IsOpen {g : H | inner ℂ v g ≠ 0} :=
    isOpen_ne_fun (continuous_const.inner continuous_id) continuous_const
  obtain ⟨g, hg, hn⟩ := hd.exists_mem_open hopen
    ⟨v, fun eq => hv.2 (inner_self_eq_zero.mp eq)⟩
  have hm := (ha g hg).const_mul (‖v‖ ^ 2)
  have hk : ‖inner ℂ v g‖ ^ 2 ≤ ‖v‖ ^ 2 * 0 :=
    ge_of_tendsto hm ((eventually_gt_atTop 0).mono fun _ hi =>
      plateau_lower L hv.apply_eq_smul hz' g hi)
  rw [mul_zero] at hk
  exact (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (show inner ℂ v g ≠ 0 from hn))).not_ge hk

/-- A compact family can be used in any order and with no limiting density of
types. The decay rate may depend on the temperature. -/
theorem arbitrary_exterior [Nontrivial H] {D : Type*} [TopologicalSpace D]
    [CompactSpace D] [Nonempty D] (B : D → Op) (P : Op)
    (hp : P * P = P) (hl : ∀ d, P * B d = P) (hr : ∀ d, B d * P = P)
    (hb : Continuous B) (hc : ∀ d, IsCompactOperator (B d - P))
    {S : Set H} (hd : Dense S)
    (ha : ∀ d, ∀ g ∈ S, Tendsto (plateau (B d - P) g) atTop (𝓝 0)) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      (∀ l : List D, l ≠ [] → ‖gap B l - P‖ ≤ r ^ l.length) ∧
      ∀ l : ℕ → List D, Tendsto (fun n => (l n).length) atTop atTop →
        Tendsto (fun n => gap B (l n)) atTop (𝓝 P) := by
  obtain ⟨d, _, hm⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    ((hb.sub continuous_const).norm.continuousOn (s := Set.univ))
  have h : ∀ c, ‖B c - P‖ ≤ ‖B d - P‖ := fun c => hm (Set.mem_univ c)
  have hs := strict_of_plateau _ (hc d) hd (ha d)
  exact ⟨_, norm_nonneg _, hs, exterior_bound B P hp hl hr (norm_nonneg _) h,
    exterior_limit B P hp hl hr (norm_nonneg _) h hs⟩

end Quench.LocalQuench
end
