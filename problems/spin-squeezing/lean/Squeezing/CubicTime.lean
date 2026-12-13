module

public import Squeezing.ThermalQuench
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# The cube-root clock for a polarized spin quench

The noise along the trial direction contains terms of order
$N^2 s^2$ and $N^3 s^4$, where $s$ is the sine of the twisting angle.
Both cancel. Keeping the quadratic term in the power estimate for the
two-site correlation is essential for the second cancellation.
-/
noncomputable section
namespace Squeezing.CubicTime

open OAT ThermalQuench

theorem power_loss_cubic (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    1 - (1-x)^n ≤ n*x - (n:ℝ)*(n-1)/2*x^2 + (n:ℝ)^3/6*x^3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have hi := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr h1)
    have he : 0 ≤ (n:ℝ)^3/6*x^4 + ((n:ℝ)+1/6)*x^3 := by positivity
    linear_combination hi + he

theorem raw_cubic (n : ℕ) (s c : ℝ) (hc : 0 ≤ c)
    (hsc : c^2 = 1-s^2) (hsmall : 2*s^2 ≤ 1) :
    raw n s c ≤ 1 + 2*(particles n)^2*s^4 + 2/3*(particles n)^4*s^6 := by
  have hc1 : c ≤ 1 := by nlinarith [sq_nonneg s]
  have hcl : 1-c ≤ s^2 := by nlinarith
  have hd : 1-c ≤ s^2/2+s^4/2 := by
    nlinarith [mul_self_le_mul_self (sub_nonneg.mpr hc1) hcl]
  have hA := mul_le_mul_of_nonneg_left (power_loss_cubic n (by positivity) hsmall)
    (show 0 ≤ ((n:ℝ)+1)/2 by positivity)
  have hC := mul_le_mul_of_nonneg_left ((power_loss n c hc hc1).trans
    (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg n)))
    (show 0 ≤ 2*(gain n s)^2 by positivity)
  unfold raw particles
  unfold gain at hC ⊢
  have hR : 0 ≤ ((n:ℝ)+1)*s^2 + (6*n+8)*s^4 +
      (11/3*(n:ℝ)^3 + 14*n^2 + 61/3*n + 32/3)*s^6 := by positivity
  linear_combination hA + hC + hR

def scale (n : ℕ) : ℝ := (particles n) ^ (1/3 : ℝ)
def angle (n : ℕ) : ℝ := Real.arcsin (1/(scale n)^2)

theorem scale_cube (n : ℕ) : scale n ^ 3 = particles n := by
  unfold scale
  rw [← Real.rpow_mul_natCast (by unfold particles; positivity)]
  norm_num

theorem scale_ge (n : ℕ) (hn : 64 ≤ n+2) : 4 ≤ scale n := by
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by unfold scale particles; positivity)
  rw [scale_cube]
  unfold particles
  have h : (64:ℝ) ≤ n+2 := by exact_mod_cast hn
  linarith


theorem size_pos (n : ℕ) : 0 < particles n := by unfold particles; positivity

theorem angle_bounds (n : ℕ) (hn : 64 ≤ n+2) :
    0 ≤ angle n ∧ angle n ≤ Real.pi/2 ∧
    Real.sin (angle n) = 1/(scale n)^2 ∧
    scale n ≤ particles n * angle n ∧
    particles n * angle n ≤ Real.pi/2 * scale n := by
  have hq := scale_ge n hn
  have hqp : 0 < scale n := by linarith
  have hs : 0 ≤ 1/(scale n)^2 := by positivity
  have hs1 : 1/(scale n)^2 ≤ 1 := by
    rw [div_le_iff₀ (by positivity : 0 < scale n ^ 2)]
    nlinarith
  have hμ : 0 ≤ angle n := Real.arcsin_nonneg.mpr hs
  have hμ' : angle n ≤ Real.pi/2 := Real.arcsin_le_pi_div_two _
  have ha : Real.sin (angle n) = 1/(scale n)^2 := Real.sin_arcsin (by linarith) hs1
  have hA : particles n * Real.sin (angle n) = scale n := by
    rw [ha, ←scale_cube]; field_simp
  refine ⟨hμ, hμ', ha, ?_, ?_⟩
  · exact hA.symm.le.trans (mul_le_mul_of_nonneg_left (Real.sin_le hμ) (size_pos n).le)
  · have h := Real.mul_le_sin hμ hμ'
    have hh := mul_le_mul_of_nonneg_left h Real.pi_pos.le
    rw [show Real.pi*(2/Real.pi*angle n)=2*angle n by field_simp] at hh
    calc
      _ ≤ particles n * (Real.pi/2 * Real.sin (angle n)) :=
        mul_le_mul_of_nonneg_left (by linarith) (size_pos n).le
      _ = _ := by rw [←hA]; ring

/-- The polarization hardly changes anywhere up to the readout time. -/
theorem contrast_interval (n : ℕ) (hn : 64 ≤ n+2) {μ : ℝ}
    (h0 : 0 ≤ μ) (ht : μ ≤ angle n) :
    1 - 1 / scale n ≤ contrast n (Real.sin μ) := by
  have hq : 0 < scale n := by linarith [scale_ge n hn]
  obtain ⟨_,hπ,hs,-⟩ := angle_bounds n hn
  have ha := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hπ ht
  have hb : 0 ≤ Real.sin μ := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hp := power_loss (n+1) (1-Real.sin μ^2)
    (by rw [←Real.cos_sq']; positivity) (by nlinarith [sq_nonneg (Real.sin μ)])
  rw [Nat.cast_succ, sub_sub_cancel] at hp
  have he : ((n:ℝ)+1)*Real.sin μ^2 ≤ 1/scale n := calc
    _ ≤ particles n * Real.sin (angle n)^2 :=
      mul_le_mul (by unfold particles; linarith) (pow_le_pow_left₀ hb ha 2)
        (sq_nonneg _) (size_pos n).le
    _ = _ := by rw [hs, ←scale_cube]; field_simp
  unfold contrast
  linarith

theorem at_angle (n : ℕ) (hn : 64 ≤ n+2) {μ : ℝ} (h0 : 0 ≤ μ)
    (ht : μ ≤ angle n) (hcos : 0 ≤ Real.cos μ) :
    3/4 ≤ contrast n (Real.sin μ) ∧
    15/16 * (particles n * Real.sin μ) ≤ gain n (Real.sin μ) ∧
    raw n (Real.sin μ) (Real.cos μ) ≤ 9/5 := by
  obtain ⟨_,hπ,hs,-⟩ := angle_bounds n hn
  have hq := scale_ge n hn
  have hp : 0 < scale n := by linarith
  have h2 : 16 ≤ scale n ^ 2 := by nlinarith
  have ha : 1/(scale n)^2 ≤ 1/16 := (div_le_iff₀ (by positivity)).2 (by linarith)
  have ha' := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hπ ht
  have hb := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  rw [hs] at ha'
  refine ⟨?_, ?_, ?_⟩
  · apply le_trans _ (contrast_interval n hn h0 ht)
    have h1 : 1/scale n ≤ 1/4 := (div_le_iff₀ hp).2 (by linarith)
    linarith
  · have hP : 64 ≤ particles n := by unfold particles; exact_mod_cast hn
    rw [←mul_assoc,gain]
    apply mul_le_mul_of_nonneg_right _ hb
    unfold particles at *
    linarith
  · have hm : 2*Real.sin μ^2 ≤ 1 := by nlinarith
    apply le_trans (raw_cubic n _ _ hcos (Real.cos_sq' _) hm)
    have hP := size_pos n
    calc
      _ ≤ 1 + 2*(particles n)^2*(1/scale n^2)^4 + 2/3*(particles n)^4*(1/scale n^2)^6 := by
        gcongr
      _ = 1 + 2*(1/(scale n)^2) + 2/3 := by rw [←scale_cube]; field_simp
      _ ≤ _ := by linarith

theorem full_gain (n : ℕ) (hn : 64 ≤ n+2) :
    particles n * Real.sin (angle n) = scale n := by
  have hp : 0 < scale n := by linarith [scale_ge n hn]
  rw [(angle_bounds n hn).2.2.1,←scale_cube]
  field_simp

theorem readout_estimates (n : ℕ) (hn : 64 ≤ n+2) :
    3/4 ≤ contrast n (Real.sin (angle n)) ∧
    15/16 * scale n ≤ gain n (Real.sin (angle n)) ∧
    raw n (Real.sin (angle n)) (Real.cos (angle n)) ≤ 9/5 := by
  simpa only [full_gain n hn] using
    at_angle n hn (angle_bounds n hn).1 le_rfl (by rw [angle, Real.cos_arcsin]; positivity)

theorem ratio_at_angle (n : ℕ) (hn : 64 ≤ n+2) (b : Fin (n+2) → Bool) {p : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1) (hb : (∑ i, sgn (b i)) = p * particles n)
    {μ G : ℝ} (h0 : 0 ≤ μ) (ht : μ ≤ angle n) (hcos : 0 ≤ Real.cos μ)
    (hG : particles n * Real.sin μ = G) (hq : 0 < G) :
    ThermalQuench.witnessXiSq n μ p b ≤ 3/(p^4*G^2) := by
  obtain ⟨hc,hg,hr⟩ := at_angle n hn h0 ht hcos
  rw [hG] at hg
  have ha : 0 ≤ 1-p^2 := by nlinarith
  have hR : signedRaw n μ p ≤ 9/5 := by
    rw [split_variance]
    linarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg p), ha,
      mul_nonneg ha (twoYY_re_nonneg n μ)]
  have hC : 0 < contrast n (Real.sin μ) := by linarith
  unfold ThermalQuench.witnessXiSq
  rw [aggregate_contrast n _ p b hb, aggregate_variance n _ p b hb]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hd := mul_le_mul
    (show (p*(15/16 * G))^2 ≤ 1 + (p*gain n (Real.sin μ))^2 from
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hg hp.le) 2).trans
        (le_add_of_nonneg_left zero_le_one))
    (mul_le_mul_of_nonneg_left hc (sq_nonneg p)) (by positivity) (by positivity)
  have hnz : 0 ≤ p^4*G^2 := by positivity
  linarith only [mul_le_mul_of_nonneg_right hR hnz, hd, hnz]

/-- The locations of reversed spins can be arbitrary. Only their total
number enters the bound through the mean input polarization $p$. -/
theorem signed_ratio (n : ℕ) (hn : 64 ≤ n+2) (b : Fin (n+2) → Bool) {p : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1) (hb : (∑ i, sgn (b i)) = p * particles n) :
    ThermalQuench.witnessXiSq n (angle n) p b ≤ 3/(p^4*scale n^2) := by
  exact ratio_at_angle n hn b hp hp' hb (angle_bounds n hn).1 le_rfl
    (by rw [angle,Real.cos_arcsin]; positivity) (full_gain n hn) (by linarith [scale_ge n hn])

end Squeezing.CubicTime
