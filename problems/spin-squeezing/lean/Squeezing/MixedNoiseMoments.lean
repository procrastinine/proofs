module

public import Squeezing.MixedNoiseGaussian

@[expose] public section

/-!
# A sharp noise floor valid at every twisting angle

We calculate the transverse plane from the mean of the averaged
density operator. A nonzero mean leaves exactly the $Y,Z$ plane,
even when the remaining contrast has reversed sign. If the angular
variance exceeds $c(N-1)x^2$, every admissible readout has cost at
least $c/((1+c)p^2)$.
-/

noncomputable section
namespace Squeezing.MixedNoise

open ChainOperators Exchange Mixed MeasureTheory ProbabilityTheory OAT
open scoped NNReal

variable {n : ℕ} {w : Config (n+2) → ℝ} {p x c q : ℝ} {d : ℝ≥0}

theorem mean_x (h : Signs w p) (x : ℝ) (d : ℝ≥0) :
    mean (common d (mixture w x)) (jx (n+2)) =
      particles n/2 * contrast n p x d := by
  rw [integrate_mean]
  simp_rw [rotated_x,h.mean_x]
  have he := integral_cos 1 d
  simp only [one_mul,one_pow,mul_one] at he
  rw [integral_mul_const,he,contrast,attenuation]
  ring

theorem mean_plane (w : Config (n+2) → ℝ) (x u v : ℝ) (d : ℝ≥0) :
    mean (common d (mixture w x)) (transverse (n+2) u v) = 0 := by
  have h := paired (mixture w x) (transverse (n+2) u v) d
  simp_rw [rotated_plane,integral_zero] at h
  linarith only [h]

theorem covariance (h : Signs w p) (x u v : ℝ) (d : ℝ≥0) :
    noise (common d (mixture w x)) (transverse (n+2) u v) =
    particles n/4 * ((1+excess n p x d)*u^2 + 2*shear n p x d*u*v + v^2) := by
  rw [noise,mean_plane,zero_pow (by decide : 2 ≠ 0),sub_zero]
  have he := paired (mixture w x) ((transverse (n+2) u v)^2) d
  simp_rw [rotated_square h] at he
  let A := ((n:ℝ)+1)*p^2*u^2/2
  have ht (θ : ℝ) :
      u^2+v^2+A*(1-Real.cos (2*θ)*Real.cos (2*x)^n)+2*Mixed.shear n p x*u*v*Real.cos θ =
      (u^2+v^2+A) + (2*Mixed.shear n p x*u*v)*Real.cos θ +
      (-A*Real.cos (2*x)^n)*Real.cos (2*θ) := by ring
  unfold A at ht
  simp_rw [ht] at he
  rw [integral_const_mul,integrate_trig] at he
  unfold excess shear
  linear_combination he/2

theorem witness_iff (h : Signs w p) :
    Witness (common d (mixture w x)) q ↔ contrast n p x d ≠ 0 ∧
      ∃ u v : ℝ, u^2+v^2=1 ∧ (1+excess n p x d)*u^2 + 2*shear n p x d*u*v + v^2 ≤
        q * contrast n p x d^2 := by
  have hn : 0 < particles n := by unfold particles; positivity
  have hy : mean (common d (mixture w x)) (Conjecture.jy (n+2)) = 0 := mean_plane _ _ 1 0 _
  have hz : mean (common d (mixture w x)) (jz (n+2)) = 0 := by
    rw [←PathQuench.transverse_z,mean_plane]
  have hM : 0 < (particles n/2 * contrast n p x d)^2 ↔ contrast n p x d ≠ 0 := by
    rw [sq_pos_iff,mul_ne_zero_iff]
    exact and_iff_right (by positivity)
  have he (u v : ℝ) :
      ((n+2:ℕ):ℝ) * noise (common d (mixture w x)) (transverse (n+2) u v) ≤
        q * (particles n/2 * contrast n p x d)^2 ↔
        (1+excess n p x d)*u^2 + 2*shear n p x d*u*v + v^2 ≤ q * contrast n p x d^2 := by
    rw [covariance h,show ((n+2:ℕ):ℝ) = particles n by simp [particles]]
    have hp : 0 < particles n^2/4 := by positivity
    conv_rhs => rw [←mul_le_mul_iff_right₀ hp]
    ring_nf
  simp only [Witness,mean_x h,hy,hz,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero,hM]
  constructor
  · rintro ⟨hP,a,u,v,hunit,ho,hcost⟩
    have ha := (mul_eq_zero.mp ho).resolve_right (mul_ne_zero (by positivity) hP)
    subst a
    rw [Complex.ofReal_zero,zero_smul ℂ (jx _),zero_add] at hcost
    exact ⟨hP,u,v,by simpa using hunit,(he u v).mp hcost⟩
  · rintro ⟨hP,u,v,hunit,hcost⟩
    refine ⟨hP,0,u,v,by simpa using hunit,zero_mul _,?_⟩
    rw [Complex.ofReal_zero,zero_smul ℂ (jx _),zero_add]
    exact (he u v).mpr hcost

theorem lower_bound (h : Signs w p) (hp : p^2 ≤ 1) (hc : 0 ≤ c)
    (hd : c*((n:ℝ)+1)*x^2 ≤ (d:ℝ)) (hw : Witness (common d (mixture w x)) q) :
    c / ((1+c)*p^2) ≤ q := by
  obtain ⟨hP,u,v,he,hq⟩ := (witness_iff h).mp hw
  have ht : 0 < contrast n p x d^2 := sq_pos_of_ne_zero hP
  have ha : contrast n p x d^2 = p^2*(Real.exp (-(d:ℝ)) * (Real.cos x^(n+1))^2) := by
    rw [contrast,mul_pow,attenuation_sq,polarization,mul_pow]
    ring
  rw [ha] at ht hq
  obtain ⟨h₁,h₂⟩ := (mul_pos_iff.mp ht).resolve_right (fun h => (sq_nonneg p).not_gt h.1)
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ h₂
  linear_combination axis_floor n hp hc hd he + (1+c)*hq

theorem all_time (hp : 0 < p) (hp' : p ≤ 1) (hc : 0 ≤ c)
    (hd : c*particles n*x^2 ≤ (d:ℝ)) (hw : Witness (common d (state (n+2) p x)) q) :
    c / ((1+c)*p^2) ≤ q := by
  have h : p^2 ≤ 1 := pow_le_one₀ hp.le hp'
  apply lower_bound (signs (n+2) hp.le hp') h hc _ hw
  apply le_trans _ hd
  unfold particles
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hc) (sq_nonneg _)

end Squeezing.MixedNoise
