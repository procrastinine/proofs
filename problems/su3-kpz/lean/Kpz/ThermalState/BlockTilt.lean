import Kpz.ThermalState.BlockComposition

/-!
# Exponential tilts of the length distribution

An arbitrarily small excess over one is enough to tilt all partial
sums by a common factor strictly larger than one. A secant estimate
for integer powers makes the choice independent of the cutoff.
-/

noncomputable section
open Finset Filter Topology
namespace Kpz.ThermalState.Block

theorem power_secant {R s ε : ℝ} (hr : 1 ≤ R) (hs : 1 ≤ s) (hsr : s ≤ R)
    (ht : s-1 ≤ ε*(R-1)) (n : ℕ) :
    s^n - 1 ≤ ε*(R^n-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      s^(n+1) - 1 = s * (s^n - 1) + (s-1) := by rw [pow_succ]; ring
      _ ≤ R * (ε * (R^n-1)) + ε*(R-1) :=
        add_le_add (mul_le_mul hsr ih (sub_nonneg.mpr (one_le_pow₀ hs))
          (zero_le_one.trans hr)) ht
      _ = ε*(R^(n+1)-1) := by rw [pow_succ]; ring

namespace Law
variable (L : Law)

theorem singleton_le : L.w 0 ≤ 1 := by
  have h := L.survival_nonneg 1
  simpa only [survival, sum_range_one, sub_nonneg] using h

theorem lower : ∃ b : ℝ, 0 < b ∧ ∀ n, b ≤ L.u n := by
  have hf (N : ℕ) : ∃ b : ℝ, 0 < b ∧ ∀ n < N, b ≤ L.u n := by
    induction N with
    | zero => exact ⟨1, zero_lt_one, by simp⟩
    | succ N ih =>
      obtain ⟨b,hb,he⟩ := ih
      refine ⟨min b (L.u N), lt_min hb (L.upos N), fun n hn => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with rfl|h
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (he n h)
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (L.converges.eventually (lt_mem_nhds (half_lt_self L.cpos)))
  obtain ⟨b,hb,he⟩ := hf N
  refine ⟨min b (L.c/2), lt_min hb (half_pos L.cpos), fun n => ?_⟩
  rcases lt_or_ge n N with h|h
  · exact (min_le_left _ _).trans (he n h)
  · exact (min_le_right _ _).trans (hN n h).le

theorem tilt {δ : ℝ} (hd : 0 < δ) :
    ∃ s : ℝ, 1 < s ∧ ∀ n, (∑ j ∈ range n, L.w j * s^(j+1)) ≤ 1 + δ := by
  obtain ⟨R,hr,hR⟩ := L.exponential_moment
  let M := ∑' j, L.w j * R^(j+1)
  have hr0 := zero_le_one.trans hr.le
  have hm : 0 ≤ M := tsum_nonneg fun j => mul_nonneg (L.wpos _).le (pow_nonneg hr0 _)
  let ε := min 1 (δ/(1+M))
  have he : 0 < ε := lt_min zero_lt_one (div_pos hd (by positivity))
  have he1 : ε ≤ 1 := min_le_left _ _
  have he2 : ε*(1+M) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let s := 1 + ε*(R-1)
  have hs : 1 < s := lt_add_of_pos_right _ (mul_pos he (sub_pos.mpr hr))
  have hsr : s ≤ R := by
    unfold s; linarith [mul_le_of_le_one_left (sub_nonneg.mpr hr.le) he1]
  refine ⟨s,hs,fun n => ?_⟩
  calc
    _ ≤ ∑ j ∈ range n, (L.w j + ε*(L.w j * R^(j+1))) := by
      refine sum_le_sum fun j _ => ?_
      have h := power_secant hr.le hs.le hsr (by unfold s; linarith) (j+1)
      rw [mul_left_comm ε, ← mul_one_add]
      exact mul_le_mul_of_nonneg_left (by linarith) (L.wpos j).le
    _ ≤ 1 + ε*M := by
      rw [sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add (sub_nonneg.mp (L.survival_nonneg n)) (mul_le_mul_of_nonneg_left
        (hR.sum_le_tsum _ (fun _ _ => mul_nonneg (L.wpos _).le (pow_nonneg hr0 _))) he.le)
    _ ≤ 1 + δ := by linarith

end Law
end Kpz.ThermalState.Block
