import Kpz.ThermalState.Sensitivity

/-!
# Replacing a finite interval by a smaller one

When a bond is removed, a Gibbs expectation on one side can be
computed with just that side's Hamiltonian. Repeating this at the two
ends gives an exponentially accurate restriction to any subinterval
containing the support with a buffer.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

variable {p k a b t m o : ℕ} {L R A : Obs d n} {β M : ℝ}

theorem ntr_separate (hl : Before p L) (hr : After p R) :
    ntr (L * R) = ntr L * ntr R := by
  rw [ntr, trace_separate hl hr]
  unfold ntr
  ring

theorem ntr_weight_ne (hL : Lᴴ = L) (β : ℝ) : ntr (weight L β) ≠ 0 := by
  rw [← coe_normalizer hL]
  exact Complex.ofReal_ne_zero.mpr (normalizer_pos hL β).ne'

theorem gibbs_ntr (hL : Lᴴ = L) (β : ℝ) (A : Obs d n) :
    gibbs L β A = ntr (weight L β * A) / ntr (weight L β) := by
  rw [eq_div_iff (ntr_weight_ne hL β), mul_comm, ← coe_normalizer hL, normalizer_gibbs hL]

theorem gibbs_sum_right (hL : Lᴴ = L) (hR : Rᴴ = R) (hl : Before p L)
    (hr : After p R) (ha : After p A) (β : ℝ) : gibbs (L+R) β A = gibbs R β A := by
  have h : (L+R)ᴴ = L+R := by rw [conjTranspose_add, hL, hR]
  rw [gibbs_ntr h, gibbs_ntr hR, weight_split (commute_separate hl hr), Matrix.mul_assoc,
    ntr_separate (hl.boltzmann _) ((hr.boltzmann _).mul ha),
    ntr_separate (hl.boltzmann _) (hr.boltzmann _), mul_div_mul_left _ _ (ntr_weight_ne hL β)]

theorem gibbs_sum_left (hL : Lᴴ = L) (hR : Rᴴ = R) (hl : Before p L)
    (hr : After p R) (ha : Before p A) (β : ℝ) : gibbs (L+R) β A = gibbs L β A := by
  have h : (L+R)ᴴ = L+R := by rw [conjTranspose_add, hL, hR]
  rw [gibbs_ntr h, gibbs_ntr hL, weight_split (commute_separate hl hr), Matrix.mul_assoc,
    (commute_separate ha (hr.boltzmann _)).symm.eq, ← Matrix.mul_assoc,
    ntr_separate ((hl.boltzmann _).mul ha) (hr.boltzmann _),
    ntr_separate (hl.boltzmann _) (hr.boltzmann _), mul_div_mul_right _ _ (ntr_weight_ne hR β)]

variable (η : Bond d) (S : Finset (Fin n)) (B : Buffer M) (hβ : correctionBound η β ≤ M)
  {A : Obs d (n+1)}

include hβ

theorem restriction_left (ha : After b A) (hb : b ≤ n+1) (hg : k + 3*t + 2 ≤ b) :
    ‖gibbs (bondEnergy η (fromSite S k)) β A - gibbs (bondEnergy η S) β A‖ *
      B.q^t ≤ B.change * ‖A‖ := by
  have hc := B.change_pos
  by_cases hz : k = 0
  · rw [hz, fromSite_zero, sub_self, norm_zero, zero_mul]
    positivity
  let j : Fin n := ⟨k-1, by omega⟩
  have hj : j.succ.val = k := by simp only [j, Fin.val_succ]; omega
  have he := cut_partition η S (by omega : 0 < k) j hj
  rw [fromSite_zero] at he
  have h := change_left η S B hβ j ha hb (by omega : j.succ.val + 3*t + 2 ≤ b)
  rwa [he, gibbs_sum_right (bondEnergy_herm _ _) (bondEnergy_herm _ _)
    (untilSite_before _ _ _ _) (fromSite_after _ _ _) (ha.weaken (by omega))] at h

theorem restriction_right (ha : Before a A) (hk : k < p) (hp : p ≤ n+1)
    (hg : a + 3*t + 1 ≤ p) :
    ‖gibbs (bondEnergy η (untilSite S k p)) β A - gibbs (bondEnergy η (fromSite S k)) β A‖ *
      B.q^t ≤ B.change * ‖A‖ := by
  have hc := B.change_pos
  by_cases hz : p = n+1
  · have he : untilSite S k p = fromSite S k := by
      ext i
      simp only [untilSite, mem_filter, and_iff_left_iff_imp]
      omega
    rw [he, sub_self, norm_zero, zero_mul]
    positivity
  let j : Fin n := ⟨p-1, by omega⟩
  have hj : j.succ.val = p := by simp only [j, Fin.val_succ]; omega
  have h := change_right η (fromSite S k) B hβ j ha (by omega : a + 3*t + 1 ≤ j.succ.val)
  rwa [cut_partition η S hk j hj, gibbs_sum_left (bondEnergy_herm _ _) (bondEnergy_herm _ _)
    (untilSite_before _ _ _ _) (fromSite_after _ _ _) (ha.weaken (by omega))] at h

theorem restriction (ha : After b A) (ha' : Before a A) (hk : k < p) (hp : p ≤ n+1)
    (hb : b ≤ n+1) (hl : k + 3*t + 2 ≤ b) (hr : a + 3*t + 1 ≤ p) :
    ‖gibbs (bondEnergy η (untilSite S k p)) β A - gibbs (bondEnergy η S) β A‖ *
      B.q^t ≤ 2 * B.change * ‖A‖ := by
  have h₁ := restriction_left η S B hβ ha hb hl
  have h₂ := restriction_right η S B hβ ha' hk hp hr
  refine (mul_le_mul_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub _
    (gibbs (bondEnergy η (fromSite S k)) β A) _) (pow_nonneg B.qpos.le _)).trans ?_
  rw [add_mul]
  exact (add_le_add h₂ h₁).trans_eq (by ring)

end Kpz.ThermalState
