module

public import Kpz.Profile.WaveUniformMoments
public import Kpz.Profile.WaveUniformExpansion

/-!
# Integrating the drift of a signed product

The constant term cancels in each pair. The remaining three explicit
terms depend on the even moments of the signed steps. At most eight
individual errors contribute to the remainder.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory

namespace Kpz.Profile.UniformColour.Certificate.Angular

namespace Weights

variable {w : Weights} {l t r : ℝ}

def acted (w : Weights) (f : ℝ → ℝ) :=
  w.m*(f w.a-f w.b) + w.k*(f w.c-f w.e)

def signed (w : Weights) (l t θ : ℝ) :=
  w.acted (fun r => kernel l θ (t*r/2))

private def explicit (w : Weights) (l t θ : ℝ) :=
  term 1 l θ * (w.moment 1*(t/2)^2) + term 2 l θ * (w.moment 2*(t/2)^4) +
    term 3 l θ * (w.moment 3*(t/2)^6)

private lemma acted_sub (w : Weights) (f g : ℝ → ℝ) :
    w.acted f - w.acted g = w.acted (fun r => f r - g r) := by
  unfold acted
  ring

private lemma acted_explicit (w : Weights) (l t θ : ℝ) :
    w.acted (fun r => cubic l θ (t*r/2)) = explicit w l t θ := by
  unfold acted cubic explicit moment
  ring

private lemma step_bound (ht : t ∈ Icc (0:ℝ) (1/500)) (hr : r ∈ Ioc (0:ℝ) 2) :
    |t*r/2| ≤ t := by
  rw [abs_of_nonneg (div_nonneg (mul_nonneg ht.1 hr.1.le) (by norm_num))]
  linarith only [mul_le_mul_of_nonneg_left hr.2 ht.1]

private lemma acted_bound (hw : w.valid) {f : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ r ∈ Ioc (0:ℝ) 2, |f r| ≤ a) : |w.acted f| ≤ 8*a := by
  obtain ⟨hm,ha',hb,hc,he⟩ := hw
  have hk : (w.m:ℝ)+w.k ≤ 4 := by exact_mod_cast hm.2
  have hx (r s : ℝ) (hr : r ∈ Ioc (0:ℝ) 2) (hs : s ∈ Ioc (0:ℝ) 2) :
      |f r-f s| ≤ 2*a := (abs_sub _ _).trans (by linarith only [h r hr,h s hs])
  unfold acted
  apply (abs_add_le _ _).trans
  simp only [abs_mul, Nat.abs_cast]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hx _ _ ha' hb) (Nat.cast_nonneg w.m))
    (mul_le_mul_of_nonneg_left (hx _ _ hc he) (Nat.cast_nonneg w.k))).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hk ha]

private lemma remainder (hw : w.valid) (ht : t ∈ Icc (0:ℝ) (1/500)) (hl : |l| ≤ 1/200)
    (θ : ℝ) : |w.signed l t θ - explicit w l t θ| ≤ 48.8*t^8 := by
  rw [signed,← acted_explicit,acted_sub]
  have hp := ht.1
  rw [show (48.8:ℝ) * t^8 = 8*(6.1*t^8) by ring]
  refine acted_bound hw (by positivity) ?_
  intro r hr
  have hh := step_bound ht hr
  refine (expansion θ hl (hh.trans ht.2)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact pow_le_pow_left₀ (by have := hr.1; positivity) ((le_abs_self _).trans hh) 8

private lemma trig_continuous (ht : t ∈ Icc (0:ℝ) (1/500)) (hr : r ∈ Ioc (0:ℝ) 2)
    (l : ℝ) : Continuous (fun θ => kernel l θ (t*r/2)) := by
  have hh (θ : ℝ) : denominator θ (t*r/2) ≠ 0 :=
    ((by norm_num : (0:ℝ)<0.9999).trans_le (denominator_lower θ ((step_bound ht hr).trans ht.2))).ne'
  unfold kernel
  apply Continuous.div _ _ hh
  · unfold numerator; fun_prop
  unfold denominator beta
  fun_prop

lemma continuous (hw : w.valid) (ht : t ∈ Icc (0:ℝ) (1/500)) (l : ℝ) :
    Continuous (w.signed l t) := by
  obtain ⟨_,ha,hb,hc,he⟩ := hw
  exact (continuous_const.mul ((trig_continuous ht ha l).sub (trig_continuous ht hb l))).add
    (continuous_const.mul ((trig_continuous ht hc l).sub (trig_continuous ht he l)))

private def part (w : Weights) (j : ℕ) (t : ℝ) :=
  |w.moment j| * (t/2)^(2*j)

private lemma majorant (hw : w.valid) (ht : t ∈ Icc (0:ℝ) (1/500)) (hl : |l| ≤ 1/200)
    (θ : ℝ) :
    |w.signed l t θ| ≤ |term 1 l θ| * w.part 1 t + |term 2 l θ| * w.part 2 t +
      |term 3 l θ| * w.part 3 t + 48.8*t^8 := by
  have he := remainder hw ht hl θ
  have hp := ht.1
  have hm : |w.signed l t θ| ≤ |explicit w l t θ| + |w.signed l t θ-explicit w l t θ| := by
    simpa only [add_sub_cancel] using abs_add_le (explicit w l t θ) (w.signed l t θ - explicit w l t θ)
  refine hm.trans (add_le_add ?_ he)
  · unfold explicit
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans_eq ?_)
    simp only [abs_mul,abs_pow,abs_of_nonneg (show 0 ≤ t/2 by positivity),part]

private lemma integral_bound (hw : w.valid) (ht : t ∈ Icc (0:ℝ) (1/500)) (hl : |l| ≤ 1/200) :
    (∫ θ in (0:ℝ)..π, |w.signed l t θ|) ≤
      3.296*w.part 1 t + 8.035*w.part 2 t + 10.045*w.part 3 t + π*(48.8*t^8) := by
  let f (j : ℕ) (θ : ℝ) := |term j l θ| * w.part j t
  have h₁ : (∫ θ in (0:ℝ)..π, |term (↑(1:ℕ)) l θ|) ≤ 3.296 := by
    have h := term_integral (by norm_num : (0:ℝ) ≤ 1) hl
    rw [show (2:ℝ)*1+3=5 by norm_num,harmonic_five_integral] at h
    push_cast
    exact h.trans (by norm_num)
  have h₂ : (∫ θ in (0:ℝ)..π, |term (↑(2:ℕ)) l θ|) ≤ 8.035 := by
    refine (term_integral (by norm_num) hl).trans ?_
    exact (add_le_add (harmonic_integral (by norm_num)) le_rfl).trans (by norm_num)
  have h₃ : (∫ θ in (0:ℝ)..π, |term (↑(3:ℕ)) l θ|) ≤ 10.045 := by
    refine (term_integral (by norm_num) hl).trans ?_
    exact (add_le_add (harmonic_integral (by norm_num)) le_rfl).trans (by norm_num)
  have hi (j : ℕ) : IntervalIntegrable (f j) volume 0 π :=
    ((term_continuous _ _).abs.mul continuous_const).intervalIntegrable _ _
  have hc : IntervalIntegrable (fun _ : ℝ => 48.8*t^8) volume 0 π := intervalIntegrable_const
  refine (intervalIntegral.integral_mono_on pi_pos.le ((continuous hw ht l).abs.intervalIntegrable _ _)
    ((((hi 1).add (hi 2)).add (hi 3)).add hc) ?_).trans ?_
  · intro θ _
    simpa only [Pi.add_apply,f,Nat.cast_ofNat,Nat.cast_one] using majorant hw ht hl θ
  rw [intervalIntegral.integral_add (((hi 1).add (hi 2)).add (hi 3)) hc,
    intervalIntegral.integral_add ((hi 1).add (hi 2)) (hi 3),
    intervalIntegral.integral_add (hi 1) (hi 2),intervalIntegral.integral_const,
    sub_zero,smul_eq_mul]
  unfold f
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const]
  have hp (j : ℕ) : 0 ≤ w.part j t := by have := ht.1; unfold part; positivity
  exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right h₁ (hp 1))
    (mul_le_mul_of_nonneg_right h₂ (hp 2))) (mul_le_mul_of_nonneg_right h₃ (hp 3))) le_rfl

theorem drift_estimate (hw : w.valid) (ht : t ∈ Icc (0:ℝ) (1/500)) (hl : |l| ≤ 1/200) :
    0.637 * (∫ θ in (0:ℝ)..π, |w.signed l t θ|) ≤ w.drift t := by
  have h := mul_le_mul_of_nonneg_left (integral_bound hw ht hl) (by norm_num : (0:ℝ) ≤ 0.637)
  have hm := mul_le_mul_of_nonneg_right pi_lt_d2.le (pow_nonneg ht.1 (8:ℕ))
  unfold part at h
  unfold drift
  norm_num at h
  linarith only [h,hm,pow_nonneg ht.1 (8:ℕ),
    mul_nonneg (abs_nonneg (w.moment 1)) (pow_nonneg ht.1 (2:ℕ)),
    mul_nonneg (abs_nonneg (w.moment 2)) (pow_nonneg ht.1 (4:ℕ)),
    mul_nonneg (abs_nonneg (w.moment 3)) (pow_nonneg ht.1 (6:ℕ))]

end Weights

end Kpz.Profile.UniformColour.Certificate.Angular
