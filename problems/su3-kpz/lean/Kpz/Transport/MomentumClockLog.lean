import Kpz.Transport.MomentumClocks

/-! Logarithmic lower bounds in the early-clock regimes. -/
noncomputable section
open Matrix Real MeasureTheory Set Filter
open scoped Topology
namespace Kpz.Transport
variable {d : ℕ} [NeZero d]

private theorem eventually_clock_window (d : ℕ) {A C : ℝ} (hA : 0 < A) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ k, Dk k*exp L ≤ A → Window d C k L := by
  let K := (4*((d:ℝ)+1)*sqrt 2*C)^3
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have loss := (tendsto_exp_loss (show (0:ℝ)<1/2 by norm_num) (3*C)).const_mul (K*A^((3:ℝ)/2))
  filter_upwards [loss.eventually (gt_mem_nhds (by simp : (K*A^((3:ℝ)/2))*0 < 1))] with L h
  intro k hk
  rw [window_iff d hC, Real.exp_neg, ← one_div, lt_div_iff₀ (exp_pos L)]
  have hd : Dk k ≤ A*exp (-L) := by rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]; exact hk
  have hpow := Real.rpow_le_rpow (Dk_nonneg k) hd (by norm_num : (0:ℝ) ≤ 3/2)
  rw [Real.mul_rpow hA.le (exp_pos _).le, ← Real.exp_mul] at hpow
  calc _ ≤ K*(A^((3:ℝ)/2)*exp (-L*(3/2)))*exp (3*C*Phi L)*exp L := by
             gcongr
       _ = (K*A^((3:ℝ)/2))*exp (-(1/2)*L+(3*C)*Phi L) := by
             simp only [mul_assoc, ← Real.exp_add]; congr 3 <;> ring
       _ < 1 := h

/-- Uniform in the observable, both instantaneous and averaged departures have logarithmic
enhancement throughout `D_k T ≤ A` for any fixed `A > 0`. -/
theorem momentum_clock_log (hd : 2 ≤ d) (A : ℝ) (hA : 0 < A) :
    ∃ c t₀ : ℝ, 0 < c ∧ 1 ≤ t₀ ∧ ∀ q : Matrix (Fin d) (Fin d) ℂ,
      qᴴ = q → q ≠ 0 → trace q = 0 → ∀ k t : ℝ, t₀ ≤ t → Dk k*t ≤ A →
      c*Dk k^2*t*log t ≤ departure q k t ∧ c*Dk k^2*t*log t ≤ averageDeparture q k t := by
  obtain ⟨a,b,C,ha,hb,hC,H⟩ := momentum_early_relaxation hd
  have hC0 := zero_lt_one.trans_le hC
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.mp (eventually_clock_window d hA hC0.le)
  obtain ⟨L₁,hΦ⟩ := Phi_little_o (show 0 < 1/(12*C) by positivity)
  let Lmin := max (2+log 2) (max L₀ L₁)
  have hlog := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have hm : 2+log 2 ≤ Lmin := le_max_left _ _
  have hm0 : 0 ≤ Lmin := by linarith
  let c := min a b / 6
  have hc : 0 < c := div_pos (lt_min ha hb) (by norm_num)
  refine ⟨c,exp Lmin,hc,Real.one_le_exp hm0,?_⟩
  intro q hH h0 htr k t ht hk
  have ht0 := (exp_pos _).trans_le ht
  let L := log t
  have hl : Lmin ≤ L := (Real.le_log_iff_exp_le ht0).mpr ht
  have he : exp L = t := Real.exp_log ht0
  have hwin := hL₀ L (((le_max_left _ _).trans (le_max_right _ _)).trans hl) k (he.symm ▸ hk)
  have hphi := hΦ L (((le_max_right _ _).trans (le_max_right _ _)).trans hl)
  rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)] at hphi
  have he' : exp (L/6+L) ≤ exp (4/3*L-2*C*Phi L) := Real.exp_le_exp.mpr (by linarith)
  have hdep := H q hH h0 htr k L (by linarith) hwin
  have hav := (hdep.2 (by linarith)).1
  have haux (z : ℝ) (hz : min a b ≤ z) :
      c*Dk k^2*t*log t ≤ z*Dk k^2*exp (4/3*L-2*C*Phi L) := by
    have Htime := mul_le_mul_of_nonneg_right (show L/6 ≤ exp (L/6) from (Real.add_one_le_exp _).trans' (by linarith))
      (exp_pos L).le
    rw [← Real.exp_add] at Htime
    have hfac := mul_le_mul_of_nonneg_left (Htime.trans he') (mul_nonneg (lt_min ha hb).le (sq_nonneg (Dk k)))
    have hfac' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz (sq_nonneg (Dk k))) (exp_pos (4/3*L-2*C*Phi L)).le
    apply le_trans _ (hfac.trans hfac')
    dsimp only [c]; rw [he]; change _ ≤ min a b*Dk k^2*(log t/6*t); ring_nf; rfl
  rw [he] at hdep hav
  exact ⟨(haux a (min_le_left _ _)).trans hdep.1.1, (haux b (min_le_right _ _)).trans hav⟩

end Kpz.Transport
