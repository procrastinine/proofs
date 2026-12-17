import Kpz.ThermalDefect.Disk

/-!
# A disk of uniform convergence for ratios with a common denominator
-/

noncomputable section
open Filter Topology Set Metric
open Kpz.Yangian.Thermodynamic

namespace Kpz.ThermalDefect

variable {ι : Type} {P : ℕ → ℂ → ℂ} {S : Set ι} {N : ℕ → ℂ → ι → ℂ}

lemma geometric_convergence {S : Set ι} {F : ℕ → ι → ℂ}
    {q : ℝ} (hq : 0 < q) (hr : q < 1)
    (hd : ∀ᶠ n in atTop, ∀ z ∈ S, ‖F (n+1) z - F n z‖ ≤ q^n) :
    ∃ g, TendstoUniformlyOn F g atTop S := by
  let D := fun n z => F (n+1) z - F n z
  have hu := tendstoUniformlyOn_tsum_nat_eventually
    (summable_geometric_of_lt_one hq.le hr) hd
  refine ⟨fun z => (∑' n, D n z) + F 0 z,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with n hn z hz
  have h := hn z hz
  change dist (∑' k, D k z) (∑ k ∈ Finset.range n, D k z) < ε at h
  rw [show ∑ k ∈ Finset.range n, D k z = F n z - F 0 z from
    Finset.sum_range_sub (fun k => F k z) n,dist_eq_norm] at h
  rw [dist_eq_norm]
  convert h using 2
  abel

lemma Controlled.uniform (hn : Controlled S N) (hp : Normalized P) (ht : Regular P)
    {q C : ℝ} (hq : 0 < q) (hq' : q < 1) (hc : 0 ≤ C)
    (hh : ∀ᶠ n in atTop, ∀ x : ℝ, |x| ≤ 1 → ∀ i ∈ S,
      ‖quotients N P (n+1) (x,i) - quotients N P n (x,i)‖ ≤ C*q^n) :
    ∃ r : ℝ, 0 < r ∧ (∀ᶠ n in atTop, ∀ z ∈ ball (0:ℂ) r, P n z ≠ 0) ∧
      ∃ g, TendstoUniformlyOn (quotients N P) g atTop (ball (0:ℂ) r ×ˢ S) := by
  obtain ⟨s,u,hs,hu,hu',he⟩ := hn.disk hp hq hq' hc hh
  obtain ⟨b,hb,hb',hhb⟩ := cube_above hu hu'
  obtain ⟨r,hr,h⟩ := ht b hb hb'
  let B := ball (0:ℂ) (min r s)
  have h₀ : ∀ᶠ n in atTop, ∀ z ∈ B, P n z ≠ 0 := by
    filter_upwards [h] with n hn z hz
    exact norm_pos_iff.mp ((pow_pos hb _).trans_le
      (hn z (lt_min_iff.mp (mem_ball_zero_iff.mp hz)).1))
  refine ⟨min r s,lt_min hr hs,h₀,geometric_convergence (q := u/b^3)
    (by positivity) ((div_lt_one (by positivity)).mpr (by simpa using hhb)) ?_⟩
  filter_upwards [he,h,(tendsto_add_atTop_nat 1).eventually h,h₀,
    (tendsto_add_atTop_nat 1).eventually h₀,eventually_ge_atTop 1] with n hn h₁ h₂ h₃ h₄ h₅
  rintro ⟨z,i⟩ ⟨hz,hi⟩
  obtain ⟨hz₁,hz₂⟩ := lt_min_iff.mp (mem_ball_zero_iff.mp hz)
  change ‖N (n+1) z i / P (n+1) z - N n z i / P n z‖ ≤ _
  rw [div_sub_div _ _ (h₄ z hz) (h₃ z hz),mul_comm (P (n+1) z),norm_div,
    norm_mul,div_pow,← pow_mul]
  refine div_le_div₀ (by positivity) (hn i hi z hz₂) (by positivity) ?_
  refine le_trans ?_ (mul_le_mul (h₂ z hz₁) (h₁ z hz₁) (by positivity) (norm_nonneg _))
  rw [← pow_add]
  exact pow_le_pow_of_le_one hb.le hb'.le (by omega)

end Kpz.ThermalDefect
