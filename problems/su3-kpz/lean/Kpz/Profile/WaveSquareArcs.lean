module

public import Kpz.Profile.WaveSquareRecovery

/-!
# Convergence on a square of real angles

At fixed side length the mean-square error tends to zero. The
Chebyshev estimate applied with an arbitrary fixed degree separates
this limit from the Taylor remainder, which tends to zero with the
degree alone.
-/

@[expose] public section

noncomputable section

open Real Set Filter
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate.Square

variable {L T M : ℝ} {F : ℕ → ℂ × ℂ → ℂ}

private theorem remainder_limit (M : ℝ) :
    Tendsto (fun k : ℕ => ((2*k+1:ℝ)*100)^2 * (3*M*(1/100:ℝ)^(2*k))) atTop (𝓝 0) := by
  have h₁ := tendsto_pow_const_mul_const_pow_of_lt_one 1
    (by norm_num : (0:ℝ) ≤ (1/100)^2) (by norm_num)
  have h₂ := tendsto_pow_const_mul_const_pow_of_lt_one 2
    (by norm_num : (0:ℝ) ≤ (1/100)^2) (by norm_num)
  have h₀ := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ (1/100)^2) (by norm_num)
  have h := (((h₂.const_mul 4).add (h₁.const_mul 4)).add h₀).mul_const (100^2*(3*M))
  simp only [mul_zero,add_zero,zero_mul] at h
  apply h.congr'
  filter_upwards with k
  rw [pow_mul]
  ring

private theorem forcing_limit (L : ℝ) :
    Tendsto (fun n : ℕ => π * (6*L*forcing L n)) atTop (𝓝 0) := by
  have h := (((tendsto_const_nhds (x:=(10:ℝ)^36 * L^6 * (log L)^2)).div_atTop
    tendsto_natCast_atTop_atTop).pow 2).const_mul (6*L)
  simpa [forcing] using h.const_mul π

theorem Dynamics.real_limit (hL : 10^27 ≤ L) (ht : 0 ≤ T) (hb : T ≤ L)
    (hf : ∀ᶠ n in atTop, Dynamics (F n) L n T)
    (hM : 0 ≤ M) (hd : ∀ᶠ n in atTop, DoubleDisk (coordinates 1 (F n)) M)
    {a b : ℝ} (ha : |a| ≤ 0.995) (hc : |b| ≤ 0.995) :
    Tendsto (fun n => coordinates 1 (F n) (a,b)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨k,hk,hk'⟩ := ((eventually_gt_atTop 0).and
    ((remainder_limit M).eventually (gt_mem_nhds hε))).exists
  have hm := (((forcing_limit L).const_mul 4).add_const
    (3*M*(1/100)^(2*k))).const_mul (((2*k+1:ℝ)*100)^2)
  rw [mul_zero,zero_add] at hm
  filter_upwards [hf,hd,hm.eventually (gt_mem_nhds hk'),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (L^9))] with n hn hh hy hn'
  have he : arcEnergy (coordinates 1 (F n)) ≤ 4*(π*(6*L*forcing L n))^2 := by
    obtain ⟨E,h₀,h₁,h₂,G,g₀,g₁,g₂,H,k₀,k₁,k₂,k₃,e,I,X,Y,hx,hz⟩ := hn
    apply (hz.restriction zero_lt_one (by linarith only [Real.pi_gt_three]) hh.analytic).trans
    rw [show 4*(π*(6*L*forcing L n))^2 = (2*π*(6*L*forcing L n))^2 by ring]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (hx.bound hL hn' ht hb) (by positivity)) 2
  have hl : 1 < L := lt_of_lt_of_le (by norm_num) hL
  have hl' := zero_lt_one.trans hl
  have hl'' := Real.log_pos hl
  have hp : 0 < (n:ℝ) := (pow_pos hl' _).trans_le hn'
  rw [dist_zero_right]
  exact (hh.uniform hM hk (by unfold forcing; positivity) he ha hc).trans_lt hy

end Kpz.Profile.UniformColour.Certificate.Square
