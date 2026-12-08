import Kpz.Transport.LogAverageBand
import Kpz.Transport.BondSpectrum

noncomputable section
open Filter Set Real MeasureTheory Matrix
open scoped Topology
namespace Kpz.Transport
open Kpz.LaxChain (LChain LConsts)
variable {c : LConsts} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem moment_main_term (X : LChain c H) {E p r s k : ℝ} (hC : 0 ≤ E)
    (h : c.bL * |k| ^ ((3:ℝ)/2) - E * k ^ 2 ≤ m1 (X.S k)) (hr : 1 ≤ r) (hr' : r ≤ 2) (heq : 3*r/2 = p)
    (hk : 0 < k) (hks : k ≤ exp (-(2/3)*s)) (hbd : 0 ≤ c.bL-E*exp (-s/3)) :
    k^p*(c.bL-E*exp (-s/3))^r ≤ freqMoment (X.S k) r := by
  haveI := X.S_prob k
  rw [abs_of_pos hk] at h
  have hs : k^((1:ℝ)/2) ≤ exp (-s/3) := by
    have hh := Real.rpow_le_rpow hk.le hks (by norm_num : (0:ℝ) ≤ 1/2)
    rw [← exp_mul] at hh
    convert hh using 2 <;> ring
  have hkp : k^((3:ℝ)/2)*k^((1:ℝ)/2) = k^2 := by rw [← Real.rpow_add hk]; norm_num
  have hm : k^((3:ℝ)/2)*(c.bL-E*exp (-s/3)) ≤ m1 (X.S k) := by
    apply le_trans _ h
    change _ ≤ c.bL*k^(3/2:ℝ)-E*k^2
    rw [← hkp]
    have hh := mul_le_mul_of_nonneg_left hs (mul_nonneg (Real.rpow_nonneg hk.le (3/2)) hC)
    linarith
  have hi := LaxChain.integrable_abs_of_ward (X.I_univ k) (X.ward k)
  have hi' := integrable_freqMoment_le_two (zero_le_one.trans hr) hr' (LaxChain.integrable_sq_of_ward (X.I_univ k) (X.ward k))
  have hh := (Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hk.le _) hbd) hm (zero_le_one.trans hr)).trans
    ((convexOn_rpow hr).map_integral_le (Real.continuous_rpow_const (zero_le_one.trans hr)).continuousOn
      isClosed_Ici (ae_of_all _ fun ω => abs_nonneg ω) hi hi')
  rw [Real.mul_rpow (Real.rpow_nonneg hk.le _) hbd,← Real.rpow_mul hk.le,show 3/2*r=p by linarith] at hh
  exact hh

def averageScore (b E p r U A s t : ℝ) :=
  momentNormalizer r*(b-E*exp (-s/3))^r - U*exp (-Phi t) - (2/r)*exp (-p*(A*Phi t))

theorem finite_log_average (c : LConsts) {p r : ℝ} (hp : 3/2 ≤ p) (hp' : p < 2) (hr : r=2*p/3) :
    ∃ U A E : ℝ, 0 < U ∧ 0 < A ∧ 0 ≤ E ∧ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (X : LChain c H) (s t : ℝ), 1 ≤ s → s ≤ t → 0 ≤ c.bL-E*exp (-s/3) →
      2*(A*Phi t) ≤ (2/3)*(t-s) →
      averageScore c.bL E p r U A s t * ((2/3)*(t-s)-2*(A*Phi t)) ≤
      momentNormalizer p * (∫ u in Ioc (exp s) (exp t), LaxChain.spatialMoment X p u * weight r u) := by
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hr' : r < 4/3 := by linarith
  have hp0 : 0 < p := by linarith
  have heq : 3*r/2=p := by linarith
  obtain ⟨E,hE,hfl⟩ := LaxChain.floor c
  obtain ⟨B,hB,T⟩ := time_window_error c
  obtain ⟨U,hU,M⟩ := T r hr0 hr'
  let A := (B+1)/(2-p)
  have hA : 0 < A := div_pos (by linarith) (by linarith)
  have hAp : (2-p)*A=B+1 := by dsimp [A]; field_simp [sub_ne_zero.mpr hp'.ne']
  refine ⟨U,A,E,hU,hA,hE,?_⟩
  intro H _ _ _ X s t hs hst hbd hWide
  let E' := A*Phi t
  let lo := exp (-(2/3)*t+E')
  let hi := exp (-(2/3)*s-E')
  have hE0 := mul_nonneg hA.le (Phi_nonneg t)
  have hsub : lo ≤ hi := exp_le_exp.mpr (by dsimp only [E']; linarith)
  have hwidth : log (hi/lo) = (2/3)*(t-s)-2*E' := by dsimp only [hi,lo]; rw [log_div (exp_pos _).ne' (exp_pos _).ne',log_exp,log_exp]; ring
  rw [← hwidth]
  apply average_band_transfer X hp0 hp' hr0 (exp_pos s) (exp_le_exp.mpr hst) (exp_pos _) hsub
  intro k hk
  have hk0 := (exp_pos _).trans hk.1
  have hks : k ≤ exp (-(2/3)*s) := hk.2.trans (exp_le_exp.mpr (by dsimp only [E']; linarith))
  have hmain := moment_main_term X hE (hfl H X k) hr1 (by linarith) heq hk0 hks hbd
  have hnorm := momentNormalizer_pos hr0 (show r<2 by linarith)
  have hu := M H X k s t hs hst
  have hEarly : U*(Dk k)^2*exp ((4/3-r)*s+B*Phi s) ≤ k^p*(U*exp (-Phi t)) := by
    have hkp : k^2 = k^p*k^(2-p) := by rw [← Real.rpow_add hk0,show p+(2-p)=2 by ring,Real.rpow_two]
    have hh := Real.rpow_le_rpow hk0.le hk.2 (show 0 ≤ 2-p by linarith)
    change _ ≤ (exp (-(2/3)*s-E'))^(2-p) at hh
    rw [← exp_mul] at hh
    have hscale : k^(2-p)*exp ((4/3-r)*s+B*Phi s) ≤ exp (-Phi t) := by
      refine (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans ?_
      rw [←exp_add,exp_le_exp]
      have hP := mul_le_mul_of_nonneg_left (Phi_mono (by linarith) hst) hB
      have hE' : E'*(2-p) = (B+1)*Phi t := by dsimp only [E']; rw [←hAp]; ring
      rw [hr]; nlinarith
    calc _ ≤ U*k^2*exp ((4/3-r)*s+B*Phi s) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Dk_sq_le k) hU.le) (exp_pos _).le
      _ ≤ _ := by
        rw [hkp]
        have := mul_le_mul_of_nonneg_left hscale (mul_nonneg hU.le (Real.rpow_nonneg hk0.le p))
        linarith
  have hLate : 2/r*exp (-r*t) ≤ k^p*(2/r*exp (-p*E')) := by
    have hh := Real.rpow_le_rpow (exp_pos _).le hk.1.le hp0.le
    change (exp (-(2/3)*t+E'))^p ≤ k^p at hh
    rw [← exp_mul] at hh
    have hv := mul_le_mul_of_nonneg_right hh (show 0 ≤ 2/r*exp (-p*E') by positivity)
    refine (le_of_eq ?_).trans hv
    rw [mul_left_comm _ (2/r),←exp_add]
    congr 2; rw [hr]; ring
  dsimp only [averageScore]
  have hl := mul_le_mul_of_nonneg_left hmain hnorm.le
  dsimp only [E'] at hLate
  linarith
end Kpz.Transport
