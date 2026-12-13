import Kpz.Headline.TraceSliceBand

/-!
# Costs along a sequence of decreasing widths

Reducing the width by a factor of two permits a larger momentum band.
After multiplying by the fourth root of the ratio of widths, each
comparison has a uniform error bound.
-/

noncomputable section

open Real Set Filter
open scoped Topology

namespace Kpz.Headline.Static.Comparison

variable {d : ℕ} {c e h M P : ℝ}

lemma Slice.local_penalty (s : Slice e) (he : 0 < e)
    (hu : s.ε ≤ 2*e) (hb : |s.b| ≤ e) (d : ℕ) :
    s.penalty d ≤ 10^10*d*e := by
  have h₁ : s.ε+|s.b| ≤ 3*e := by linarith only [hu,hb]
  have h₂ : |s.t|/s.ε ≤ 1/e := by
    have := s.positive
    gcongr
    · exact s.temporal
    · exact s.lower
  have := s.positive
  calc
    _ ≤ 360000000*d*(3*e)^2*(2/e+1/e) := by
      unfold Slice.penalty
      gcongr
      exact s.spatial
    _ = 9720000000*d*e := by field_simp; ring
    _ ≤ _ := by gcongr; norm_num

def factor (h e : ℝ) := (h/e)^(1/4:ℝ)

def cost (d : ℕ) (c h M : ℝ) := 1/M + M*(c/4+10^10)*d*h

lemma factor_ge (he : 0 < e) (hh : e ≤ h) : 1 ≤ factor h e :=
  one_le_rpow ((one_le_div he).mpr hh) (by norm_num)

lemma factor_fourth (he : 0 < e) (hh : e ≤ h) : factor h e ^ 4 = h/e := by
  have := he.trans_le hh
  unfold factor
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

lemma band_range (he : 0 < e) (hh : e ≤ h) (hM : 1 ≤ M) (hm : M ≤ 1/h) :
    1 ≤ M*factor h e ∧ M*factor h e ≤ 1/e := by
  have h₁ := factor_ge he hh
  have h₂ := he.trans_le hh
  refine ⟨one_le_mul_of_one_le_of_one_le hM h₁,?_⟩
  calc
    _ ≤ 1/h*(factor h e)^4 :=
      mul_le_mul hm (le_self_pow₀ h₁ (by decide)) (by linarith) (by positivity)
    _ = _ := by rw [factor_fourth he hh]; field_simp

lemma cost_nonneg (hc : 0 ≤ c) (hh : 0 < h) (hM : 1 ≤ M) :
    0 ≤ cost d c h M := by
  have := zero_lt_one.trans_le hM
  unfold cost
  positivity

lemma cost_local (hd : 1 ≤ (d:ℝ)) (hc : 0 ≤ c) (he : 0 < e)
    (hh : e ≤ h) (hh' : h ≤ 1) (hM : 1 ≤ M) (hp : P ≤ 3*(10^10*d*e)) :
    2*e^2+6/(M*factor h e)+2*(M*factor h e)*(rate d c h e+P) ≤
      8*cost d c h M/factor h e := by
  have h₁ := factor_ge he hh
  have h₂ := zero_lt_one.trans_le h₁
  have h₃ := he.trans_le hh
  have h₄ := zero_lt_one.trans_le hM
  have h₅ : e^2*factor h e ≤ M*d*h := by
    have h₅' : e*factor h e ≤ h := (le_div_iff₀' he).mp
      ((le_self_pow₀ h₁ (by decide : 4 ≠ 0)).trans_eq (factor_fourth he hh))
    rw [sq,mul_assoc]
    exact mul_le_mul (hh.trans (hh'.trans (one_le_mul_of_one_le_of_one_le hM hd)))
      h₅' (by positivity) (by positivity)
  have h₆ : rate d c h e + P ≤ (c+3*10^10)*d*e*factor h e := by
    change c*d*e*factor h e+P ≤ _
    linarith only [hp,le_mul_of_one_le_right
      (by positivity : 0 ≤ 3*(10^10*d*e)) h₁,
      mul_nonneg (by positivity : 0 ≤ c*d*e) h₂.le]
  have h₇ : M*factor h e*(rate d c h e + P)*factor h e ≤
      M*(c+3*10^10)*d*h := by
    calc
      _ ≤ M*factor h e*((c+3*10^10)*d*e*factor h e)*factor h e := by gcongr
      _ = M*(c+3*10^10)*d*e*factor h e^3 := by ring
      _ ≤ M*(c+3*10^10)*d*e*factor h e^4 := by
        gcongr; norm_num
      _ = _ := by rw [factor_fourth he hh]; field_simp
  rw [le_div_iff₀ h₂,add_mul,add_mul,show 6/(M*factor h e)*factor h e = 6/M by field_simp,
    show 6/M = 6*(1/M) by ring]
  unfold cost
  linarith only [h₅,h₇,show 0 ≤ 1/M by positivity,show 0 ≤ M*d*h by positivity]

lemma factor_half (he : 0 < e) (hh : 2*e ≤ h) :
    (7/6)*factor h (2*e) ≤ factor h e := by
  have hz := he.trans_le (show e ≤ h by linarith)
  have h₀ := zero_lt_one.trans_le (factor_ge he (show e ≤ h by linarith))
  by_contra! ht
  have hw := pow_lt_pow_left₀ ht h₀.le (by decide : 4 ≠ 0)
  rw [mul_pow,factor_fourth (by positivity) hh,
    factor_fourth he (show e ≤ h by linarith)] at hw
  field_simp at hw
  linarith

theorem cost_limit {V : ℝ → ℝ} {L Q : ℝ} (hh : 0 < h) (hP : 0 ≤ P)
    (hi : |V h| ≤ 16*Q)
    (hs : ∀ e : ℝ, 0 < e → 2*e ≤ h → |V (2*e)-V e| ≤ 48*P/factor h e)
    (hl : Tendsto V (𝓝[>] 0) (𝓝 L)) : |L| ≤ 288*P+16*Q := by
  let u := fun n : ℕ => h*(1/2:ℝ)^n
  have hu (n : ℕ) : 0 < u n := by unfold u; positivity
  have hu' (n : ℕ) : u n ≤ h :=
    mul_le_of_le_one_right hh.le (pow_le_one₀ (by norm_num) (by norm_num))
  have he (n : ℕ) : |V (u n)| + 288*P/factor h (u n) ≤ 288*P+16*Q := by
    induction n with
    | zero =>
      simp only [u,pow_zero,mul_one,factor,div_self hh.ne',Real.one_rpow,div_one]
      linarith
    | succ n ih =>
      have hd : 2*u (n+1) = u n := by unfold u; rw [pow_succ]; ring
      have hr : 2*u (n+1) ≤ h := hd.trans_le (hu' n)
      have hb := hs _ (hu _) hr
      rw [hd,abs_sub_comm] at hb
      have h₁ := factor_half (hu _) hr
      rw [hd] at h₁
      have h₂ := zero_lt_one.trans_le (factor_ge (hu n) (hu' n))
      have h₃ := zero_lt_one.trans_le (factor_ge (hu (n+1)) (hu' _))
      have h₄ : 336*P/factor h (u (n+1)) ≤ 288*P/factor h (u n) := by
        rw [div_le_div_iff₀ h₃ h₂]
        linarith only [mul_le_mul_of_nonneg_left h₁ hP]
      simp only [div_eq_mul_inv] at ih hb h₄ ⊢
      linarith only [ih,hb,h₄,abs_sub_abs_le_abs_sub (V (u (n+1))) (V (u n))]
  have hm : Tendsto u atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,.of_forall hu⟩
    simpa only [u,mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).const_mul h)
  refine le_of_tendsto' (hl.comp hm).abs fun n => ?_
  change |V (u n)| ≤ _
  have hz := zero_lt_one.trans_le (factor_ge (hu n) (hu' n))
  linarith only [he n,hP,show 0 ≤ 288*P/factor h (u n) by positivity]

end Kpz.Headline.Static.Comparison
