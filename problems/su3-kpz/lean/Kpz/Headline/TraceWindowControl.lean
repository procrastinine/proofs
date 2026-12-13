import Kpz.Headline.TraceErrors
import Kpz.Profile.WaveContactBand
import Kpz.Profile.WaveContactChannel
import Kpz.Profile.WaveFirstTest

/-!
# A quantitative harmonic estimate for the physical spin chain
-/

noncomputable section

open Real Filter Set Matrix MeasureTheory ProbabilityTheory

namespace Kpz.Headline.Static.Comparison

open Kpz.Profile Kpz.Profile.Cut Kpz.Transport Kpz.LaxFamily
open JointRows.Continuation

variable {Y : Type*} [MeasurableSpace Y] {κ : Kernel ℝ Y} [IsMarkovKernel κ]
  {d n : ℕ} [NeZero d] {S : Setting n d} {hS : IsDefiningSU S}
  {Q q : Matrix (Fin d) (Fin d) ℂ} {J : JointRows hS q Q κ}
  {N M e c h : ℝ}

def channelCost (d N : ℝ) := 3*10^18*log (2*d)*log N^2*(1+log N/10^11)

omit [NeZero d] in
lemma channel_large (hd : 2 ≤ d) (hn : 10^8 ≤ N) :
    10^15 ≤ channelCost d N := by
  have h := Kpz.Profile.Scatter.Chain.log_lower hd
  have hl : 1 ≤ log N := (Real.le_log_iff_exp_le (by linarith)).mpr (by
    linarith only [hn,Real.exp_one_lt_d9])
  have hp : 1 ≤ 1+log N/10^11 := by linarith
  unfold channelCost
  exact (by norm_num : (10:ℝ)^15 ≤ 3*10^18*1*1*1).trans (by gcongr; exact one_le_pow₀ hl)

omit [NeZero d] in
private lemma region (hd : 2 ≤ d) (he : 0 < e) (he' : e ≤ 1/(16*d))
    (hn : (2*d/e)^80000 ≤ N) :
    10^8 ≤ N ∧ (2*d)^80000 ≤ N ∧ 2*(d:ℝ) ≤ e*N/2 ∧
    (∀ s : ℝ, s ≤ N/e^21 → 0 ≤ s → s^8 ≤ N^9) ∧
    (∀ k : ℝ, |k| ≤ π → e^16/(2*N^2) ≤ |k| → 1/(4*N^3) ≤ Dk k) := by
  obtain ⟨hN,_,hg,_⟩ := Smear.scale_size (by decide : 168 ≤ 80000) hd he he' hn
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have he₁ : e ≤ 1 := he'.trans ((div_le_one (by linarith)).mpr (by linarith))
  have hn' : 0 < N := by linarith
  have h₂ : 2*(d:ℝ) ≤ 2*d/e := (le_div_iff₀ he).mpr (mul_le_of_le_one_right (by positivity) he₁)
  have h₃ : 2 ≤ 2*(d:ℝ)/e := by linarith
  refine ⟨hN,(pow_le_pow_left₀ (by positivity) h₂ _).trans hn,?_,?_,?_⟩
  · have hu : (2*d/e)^2 ≤ N := (pow_le_pow_right₀ (by linarith : 1 ≤ 2*(d:ℝ)/e)
        (by decide : 2 ≤ 80000)).trans hn
    have hv := (mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ 2*(d:ℝ)/e)).trans
      ((sq _).symm.le.trans hu)
    rw [← mul_div_assoc,div_le_iff₀ he] at hv
    linarith
  · intro s hs hs'
    calc
      _ ≤ (N/e^21)^8 := by gcongr
      _ = N^8 * e⁻¹^168 := by rw [div_pow,← pow_mul,inv_pow,div_eq_mul_inv]
      _ ≤ N^8*N := by gcongr
      _ = _ := by ring
  · intro k hk hk'
    have hi := (one_le_inv₀ he).mpr he₁
    have hh : e⁻¹^16 ≤ N := (pow_le_pow_right₀ hi (by decide : 16 ≤ 168)).trans hg
    rw [inv_pow,inv_le_iff_one_le_mul₀ (by positivity)] at hh
    have hl : 1/(2*N^3) ≤ |k| := by
      refine le_trans ?_ hk'
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg N)]
    have hw : 1/2 ≤ 2/π := (le_div_iff₀ pi_pos).mpr (by linarith only [Real.pi_le_four])
    refine le_trans ?_ ((mul_le_mul hw hl (by positivity) (by positivity)).trans
      (Dk_ge_abs_jordan hk))
    apply le_of_eq
    field_simp
    ring

theorem physical_errors (A : J.Continuation) (hJ : J.Physical) (hq : trace q = 0)
    (hd : 10^250 ≤ d) (he : 0 < e) (he' : e ≤ 1/(16*d)) (hN : (2*d/e)^80000 ≤ N)
    (hM : M ≤ 1/e) (hc : 15*channelCost d N ≤ c) : Errors A.realRows c e N M := by
  obtain ⟨hn,hn',hd',hs,hk⟩ := region S.two_le he he' hN
  filter_upwards [A.uniform_channel hJ hq hd hn',A.regular hJ,
    A.fusion_band hJ hq (by decide : 168 ≤ 80000) he he' hN hM,ae_brillouin]
      with k hch hr hf hb hk₁ hk₂ Z a r h₁ h₂ x
  let i : RowIndex d := (a,r)
  have hs' : 2*d ≤ i.2+1 := by exact_mod_cast hd'.trans h₁
  have ha := hch i hs' (hs _ h₂ (by positivity))
  have hu := hr.explicit_defect hn (hk k hb.2 hk₁) (channel_large S.two_le hn) x Z
    rfl ((hf hk₁ hk₂).2 i h₁ h₂ 0 x) (fun u => ha u x Z)
  exact hu.trans (by change 15*channelCost d N*d*Dk k^2*((r:ℝ)+1+|x|)^2 ≤ _; gcongr)

end Kpz.Headline.Static.Comparison
