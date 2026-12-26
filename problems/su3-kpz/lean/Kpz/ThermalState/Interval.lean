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

variable (η : Bond d) (S : Finset (Fin n)) {f : One d} (hf : η.Conserves f) (hh : fᴴ = f)
  (B : Buffer M) (hβ : correctionBound η β ≤ M) {A : Obs d (n+1)}

section Field
include hf hh hβ

theorem field_left (ha : After b A) (hb : b ≤ n+1) (hg : k + 3*t + 2 ≤ b) :
    ‖gibbs (polarized η (fromSite S k) β f k (n+1)) 1 A - gibbs (polarized η S β f 0 (n+1)) 1 A‖ *
      B.q^t ≤ B.change * ‖A‖ := by
  have hc := B.change_pos
  by_cases hz : k = 0
  · rw [hz, fromSite_zero, sub_self, norm_zero, zero_mul]
    positivity
  let j : Fin n := ⟨k-1, by omega⟩
  have hj : j.succ.val = k := by simp only [j, Fin.val_succ]; omega
  have he := polarized_split η S β f (by omega : 0 < k) (by omega) j hj
  rw [fromSite_zero] at he
  have h := change_left η S hf hh B hβ j ha hb (by omega : j.succ.val + 3*t + 2 ≤ b)
  rwa [he, gibbs_sum_right (polarized_herm _ _ _ hh _ _) (polarized_herm _ _ _ hh _ _)
    (polarized_before _ _ _ _ _ _) (polarized_after _ _ _ _ _) (ha.weaken (by omega))] at h

omit hf hβ in
/-- Sites to the left of all bonds and of the observable do not matter. -/
theorem field_outside (T : Finset (Fin n)) (ht : After k (bondEnergy η T)) (ha : After k A) (hk : k ≤ n+1) :
    gibbs (polarized η T β f 0 (n+1)) 1 A = gibbs (polarized η T β f k (n+1)) 1 A := by
  have he : polarized η T β f 0 (n+1) = -fieldSites f n 0 k + polarized η T β f k (n+1) := by
    rw [polarized, polarized, fieldSites_add f (Nat.zero_le k) hk]
    abel
  rw [he]
  exact gibbs_sum_right (by rw [conjTranspose_neg, fieldSites_herm hh]) (polarized_herm _ _ _ hh _ _)
    (by simpa only [neg_one_smul] using (fieldSites_before f n 0 k).smul (-1)) ((ht.real β).sub (fieldSites_after f n k (n+1))) ha 1

theorem field_right (ha : After k A) (ha' : Before a A) (hk : k < p) (hp : p ≤ n+1) (hg : a + 3*t + 1 ≤ p) :
    ‖gibbs (polarized η (untilSite S k p) β f k p) 1 A - gibbs (polarized η (fromSite S k) β f k (n+1)) 1 A‖ *
      B.q^t ≤ B.change * ‖A‖ := by
  have hc := B.change_pos
  by_cases hz : p = n+1
  · have he : untilSite S k p = fromSite S k := by
      ext i
      simp only [untilSite, mem_filter, and_iff_left_iff_imp]
      omega
    rw [he, hz, sub_self, norm_zero, zero_mul]
    positivity
  let j : Fin n := ⟨p-1, by omega⟩
  have hj : j.succ.val = p := by simp only [j, Fin.val_succ]; omega
  have h := change_right η (fromSite S k) hf hh B hβ j ha' (by omega : a + 3*t + 1 ≤ j.succ.val)
  have h₁ := (untilSite_after η S k p).add ((fromSite_after η S p).weaken hk.le)
  rw [← cut_partition η S hk j hj] at h₁
  rwa [field_outside η hh _ (fromSite_after η S k) ha (by omega), field_outside η hh _ h₁ ha (by omega),
    polarized_split η S β f hk hp j hj, gibbs_sum_left (polarized_herm _ _ _ hh _ _) (polarized_herm _ _ _ hh _ _)
    (polarized_before _ _ _ _ _ _) (polarized_after _ _ _ _ _) (ha'.weaken (by omega))] at h

theorem field_interval (ha : After b A) (ha' : Before a A) (hk : k < p) (hp : p ≤ n+1)
    (hb : b ≤ n+1) (hl : k + 3*t + 2 ≤ b) (hr : a + 3*t + 1 ≤ p) :
    ‖gibbs (polarized η (untilSite S k p) β f k p) 1 A - gibbs (polarized η S β f 0 (n+1)) 1 A‖ *
      B.q^t ≤ 2 * B.change * ‖A‖ := by
  have h₁ := field_left η S hf hh B hβ ha hb hl
  have h₂ := field_right η S hf hh B hβ (ha.weaken (by omega)) ha' hk hp hr
  refine (mul_le_mul_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub _
    (gibbs (polarized η (fromSite S k) β f k (n+1)) 1 A) _) (pow_nonneg B.qpos.le _)).trans ?_
  rw [add_mul]
  exact (add_le_add h₂ h₁).trans_eq (by ring)

end Field

include hβ

theorem restriction_right (ha : Before a A) (hp₀ : 0 < p) (hp : p ≤ n+1) (hg : a + 3*t + 1 ≤ p) :
    ‖gibbs (bondEnergy η (untilSite S 0 p)) β A - gibbs (bondEnergy η S) β A‖ *
      B.q^t ≤ B.change * ‖A‖ := by
  have h := field_right η S (conserves_zero η) conjTranspose_zero B hβ (k := 0) (fun _ hj => absurd hj (Nat.not_lt_zero _)) ha hp₀ hp hg
  rwa [polarized_zero, polarized_zero, gibbs_scale, gibbs_scale, fromSite_zero] at h

theorem restriction (ha : After b A) (ha' : Before a A) (hk : k < p) (hp : p ≤ n+1)
    (hb : b ≤ n+1) (hl : k + 3*t + 2 ≤ b) (hr : a + 3*t + 1 ≤ p) :
    ‖gibbs (bondEnergy η (untilSite S k p)) β A - gibbs (bondEnergy η S) β A‖ *
      B.q^t ≤ 2 * B.change * ‖A‖ := by
  have h := field_interval η S (conserves_zero η) conjTranspose_zero B hβ ha ha' hk hp hb hl hr
  rwa [polarized_zero, polarized_zero, gibbs_scale, gibbs_scale] at h

end Kpz.ThermalState
