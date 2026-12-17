import Kpz.ThermalState.BlockTail

/-!
# Normalization and exponential moments of the length law

Choose an exponential weight close enough to one. Summation by
parts bounds the weighted length sum in terms of the weighted tail
sum with a small coefficient. The renewal estimate gives the reverse
bound with a bounded coefficient. Combining them proves both series
converge, and hence that the lengths have total mass one.
-/

noncomputable section
open Finset Filter Topology
namespace Kpz.ThermalState.Block

namespace Law
variable (L : Law) {s A : ℝ}

theorem choose_weight :
    ∃ s A : ℝ, 1 < s ∧ 0 ≤ A ∧ s*L.ρ < 1 ∧
      L.K * (1-s*L.ρ)⁻¹ ≤ A ∧ (s-1)*(1+A) ≤ L.c/2 := by
  let b := (1-L.ρ)/2
  let A := L.K * b⁻¹
  let u := min b ((L.c/2)/(1+A))
  have hb : 0 < b := half_pos (sub_pos.mpr L.small)
  have hA : 0 ≤ A := mul_nonneg L.bound (inv_pos.mpr hb).le
  have hu : 0 < u := lt_min hb (div_pos (half_pos L.cpos) (by positivity))
  have hl : u ≤ b := min_le_left _ _
  have hr : u ≤ (L.c/2)/(1+A) := min_le_right _ _
  have hs : b ≤ 1-(1+u)*L.ρ := by
    have h := (mul_le_of_le_one_right hu.le L.small.le).trans hl
    unfold b at *
    linarith
  refine ⟨1+u,A,by linarith,hA,by linarith,?_,?_⟩
  · exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using one_div_le_one_div_of_le hb hs) L.bound
  · rw [add_sub_cancel_left]
    exact (le_div_iff₀ (by positivity)).mp hr

theorem tails_bound (hs : 1 < s) (hA : 0 ≤ A) (hr : s*L.ρ < 1)
    (he : L.K * (1-s*L.ρ)⁻¹ ≤ A) (hδ : (s-1)*(1+A) ≤ L.c/2)
    (n : ℕ) : L.tails s n ≤ (1+2*A)/(L.c/2) := by
  have hp := zero_le_one.trans hs.le
  have hh := L.lengths_nonneg hp n
  have ht := L.tails_nonneg hp n
  have h : L.c * L.tails s n ≤ 1 + 2*A + (L.c/2) * L.tails s n := by
    calc
      _ ≤ L.lengths s n + L.K * (1-s*L.ρ)⁻¹ * (1+L.lengths s n) := L.tails_le hp hr n
      _ ≤ L.lengths s n + A * (1+L.lengths s n) := by gcongr
      _ = A + (1+A)*L.lengths s n := by ring
      _ ≤ A + (1+A)*(1+(s-1)*L.tails s n) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (L.lengths_le hs.le n) (by positivity))
      _ = 1 + 2*A + (s-1)*(1+A)*L.tails s n := by ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hδ ht)
  rw [le_div_iff₀ (half_pos L.cpos)]
  linarith

theorem exponential :
    ∃ s : ℝ, 1 < s ∧ Summable (fun n => L.survival n * s^n) ∧
      Summable (fun n => L.w n * s^(n+1)) := by
  obtain ⟨s,A,hs,hA,hr,he,hδ⟩ := L.choose_weight
  have hp := zero_le_one.trans hs.le
  have h := L.tails_bound hs hA hr he hδ
  have ht := summable_of_sum_range_le (f := fun n => L.survival n * s^n)
    (fun n => mul_nonneg (L.survival_nonneg n) (pow_nonneg hp _)) h
  have hl : Summable (L.weighted s) := by
    refine summable_of_sum_range_le (c := 1 + (s-1) * ((1+2*A)/(L.c/2)))
      (fun n => mul_nonneg (L.wpos _).le (pow_nonneg hp _)) (fun n => ?_)
    exact (L.lengths_le hs.le n).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h n) (sub_nonneg.mpr hs.le)))
  refine ⟨s, hs, ht, ?_⟩
  simpa only [weighted, pow_succ, mul_assoc] using hl.mul_right s

theorem survival_summable : Summable L.survival := by
  obtain ⟨s,hs,ht,_⟩ := L.exponential
  refine ht.of_norm_bounded fun i => ?_
  rw [Real.norm_of_nonneg (L.survival_nonneg i)]
  exact le_mul_of_one_le_right (L.survival_nonneg i) (one_le_pow₀ hs.le)

theorem normalized : HasSum L.w 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => (L.wpos n).le)]
  have ht := (tendsto_const_nhds (x := (1:ℝ))).sub L.survival_summable.tendsto_atTop_zero
  simpa only [survival, sub_sub_cancel, sub_zero] using ht

theorem exponential_moment : ∃ s : ℝ, 1 < s ∧ Summable (fun n => L.w n * s^(n+1)) := by
  obtain ⟨s,hs,_,hw⟩ := L.exponential
  exact ⟨s,hs,hw⟩

end Law
end Kpz.ThermalState.Block
