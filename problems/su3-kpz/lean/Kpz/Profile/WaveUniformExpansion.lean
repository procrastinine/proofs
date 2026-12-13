module

public import Kpz.Profile.WaveUniformArc

/-!
# A finite expansion of the centred angular kernel

Pairing the arguments with opposite translations gives a rational
function of the squared step. Multiplying by its denominator determines
the first four coefficients and leaves an explicit polynomial remainder.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory

namespace Kpz.Profile.UniformColour.Certificate.Angular

def beta (θ : ℝ) := 2 - 4 * cos θ^2

lemma beta_abs (θ : ℝ) : |beta θ| ≤ 2 := by
  unfold beta
  rw [abs_le]
  constructor <;> linarith only [sin_sq_add_cos_sq θ,sq_nonneg (sin θ),sq_nonneg (cos θ)]

private lemma beta_eq (θ : ℝ) : beta θ = -2*cos (2*θ) := by
  rw [beta,cos_two_mul]
  ring

private lemma harmonic_step (m θ : ℝ) :
    harmonic (m+2) θ + beta θ * harmonic m θ + harmonic (m-2) θ =
      2*sin θ*sin (2*θ)*sin (m*θ) := by
  unfold harmonic
  rw [beta_eq,add_mul m,sub_mul m,sin_add,sin_sub,cos_add,cos_sub]
  ring

private lemma harmonic_twice (m θ : ℝ) :
    harmonic (m+4) θ + 2*beta θ*harmonic (m+2) θ + (beta θ^2+2)*harmonic m θ +
      2*beta θ*harmonic (m-2) θ + harmonic (m-4) θ = 0 := by
  have hP := harmonic_step (m+2) θ
  have hN := harmonic_step (m-2) θ
  rw [show m+2+2 = m+4 by ring,add_sub_cancel_right,add_mul m,sin_add] at hP
  rw [show m-2-2 = m-4 by ring,sub_add_cancel,sub_mul m,sin_sub] at hN
  linear_combination hP + beta θ * harmonic_step m θ + hN +
    (2*sin θ*sin (2*θ)*sin (m*θ)) * beta_eq θ

private lemma recurrence (l j θ : ℝ) :
    term (j+2) l θ + 2*beta θ*term (j+1) l θ + (beta θ^2+2)*term j l θ +
      2*beta θ*term (j-1) l θ + term (j-2) l θ = 0 := by
  unfold term
  linear_combination (norm := ring_nf) harmonic_twice (2*j+3) θ - l * harmonic_twice (2*j+2) θ

private lemma harmonic_four (θ : ℝ) : harmonic 4 θ = (12*cos θ^2-2)*sin θ^3 := by
  rw [harmonic,show (4:ℝ)*θ = 2*(2*θ) by ring,sin_two_mul,cos_two_mul,sin_two_mul,cos_two_mul,cos_two_mul]
  linear_combination (-sin θ * (12*cos θ^2-2)) * sin_sq_add_cos_sq θ

private lemma term_neg_one (l θ : ℝ) : term (-1) l θ = 0 := by
  norm_num [term,harmonic]
  ring

private lemma term_neg_two (l θ : ℝ) : term (-2) l θ = l*sin θ^3 := by
  have he : harmonic (-2) θ = -harmonic 2 θ := by
    rw [harmonic,harmonic,neg_mul,Real.sin_neg,Real.cos_neg]
    ring
  unfold term
  rw [show (2:ℝ)* -2+2 = -2 by norm_num,he,harmonic_two]
  norm_num [harmonic]
  ring

lemma term_zero (l θ : ℝ) : term 0 l θ = (4*cos θ-l)*sin θ^3 := by
  rw [term,mul_zero,zero_add,zero_add,harmonic_two,harmonic_three]
  ring

private lemma term_one (l θ : ℝ) :
    term 1 l θ + 2*beta θ*term 0 l θ = (4*cos θ-l*(2+4*cos θ^2))*sin θ^3 := by
  rw [term_zero,term,show (2:ℝ)*1+3=5 by norm_num,show (2:ℝ)*1+2=4 by norm_num,
    harmonic_five,harmonic_four,beta]
  ring

def denominator (θ t : ℝ) := (1 + beta θ*t^2 + t^4)^2

def numerator (l θ t : ℝ) :=
  sin θ^3*(4*cos θ*(1+t^2)-l*((1+t^2)^2+4*cos θ^2*t^2))

def kernel (l θ t : ℝ) := numerator l θ t / denominator θ t

def cubic (l θ t : ℝ) :=
  term 0 l θ + term 1 l θ*t^2 + term 2 l θ*t^4 + term 3 l θ*t^6

def tail (l θ t : ℝ) :=
  term 4 l θ - (term 1 l θ + 2*beta θ*term 2 l θ + (beta θ^2+2)*term 3 l θ)*t^2 -
    (term 2 l θ + 2*beta θ*term 3 l θ)*t^4 - term 3 l θ*t^6

set_option maxHeartbeats 900000 in
lemma identity (l θ t : ℝ) :
    numerator l θ t - denominator θ t * cubic l θ t = tail l θ t*t^8 := by
  have h₂ := recurrence l 0 θ
  have h₃ := recurrence l 1 θ
  have h₄ := recurrence l 2 θ
  norm_num [term_neg_one,term_neg_two] at h₂ h₃ h₄
  unfold denominator numerator cubic tail
  linear_combination -term_zero l θ - t^2 * term_one l θ - t^4 * h₂ - t^6 * h₃ - t^8 * h₄


variable {l t : ℝ}

lemma denominator_lower (θ : ℝ) (ht : |t| ≤ 1/500) : 0.9999 ≤ denominator θ t := by
  have ht' : t^2 ≤ (1/500:ℝ)^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ht 2
  have h₁ := mul_le_mul_of_nonneg_right (abs_le.mp (beta_abs θ)).1 (sq_nonneg t)
  have h₂ : 0.99999 ≤ 1 + beta θ*t^2 + t^4 := by
    linarith only [ht',h₁,sq_nonneg (t^2)]
  exact (by norm_num : (0.9999:ℝ) ≤ 0.99999^2).trans (pow_le_pow_left₀ (by norm_num) h₂ 2)

private lemma tail_bound (θ : ℝ) (hl : |l| ≤ 1/200) (ht : |t| ≤ 1/500) :
    |tail l θ t| ≤ 6.04 := by
  have hb (k : ℝ) (hk : k ∈ Icc (0:ℝ) 4) := term_bound hk hl θ
  have h₂ := beta_abs θ
  have h₁ : |term 1 l θ + 2*beta θ*term 2 l θ + (beta θ^2+2)*term 3 l θ| ≤ 67 := by
    apply (abs_add_le _ _).trans
    refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_nonneg (show 0 ≤ beta θ^2+2 by positivity),← sq_abs (beta θ)]
    have ht₁ := hb 1 (by norm_num)
    have ht₂ := hb 2 (by norm_num)
    have ht₃ := hb 3 (by norm_num)
    refine le_trans ?_ (show (6.03:ℝ) + 2*2*6.03 + (2^2+2)*6.03 ≤ 67 by norm_num)
    gcongr
  have h₃ : |term 2 l θ + 2*beta θ*term 3 l θ| ≤ 31 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have ht₂ := hb 2 (by norm_num)
    have ht₃ := hb 3 (by norm_num)
    refine le_trans ?_ (show (6.03:ℝ) + 2*2*6.03 ≤ 31 by norm_num)
    gcongr
  unfold tail
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans
    ((add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl).trans ?_))
  rw [abs_mul,abs_mul,abs_mul,abs_pow,abs_pow,abs_pow]
  have ht₃ := hb 3 (by norm_num)
  have ht₄ := hb 4 (by norm_num)
  refine le_trans ?_ (show (6.03:ℝ)+67*(1/500)^2+31*(1/500)^4+6.03*(1/500)^6 ≤ 6.04 by norm_num)
  gcongr

lemma expansion (θ : ℝ) (hl : |l| ≤ 1/200) (ht : |t| ≤ 1/500) :
    |kernel l θ t - cubic l θ t| ≤ 6.1 * t^8 := by
  have hd := denominator_lower θ ht
  have hp : 0 < denominator θ t := by linarith only [hd]
  rw [kernel,div_sub' hp.ne',identity,abs_div,
    abs_of_pos hp,abs_mul,abs_of_nonneg (show 0 ≤ t^8 by positivity),div_le_iff₀ hp]
  rw [mul_right_comm (6.1:ℝ)]
  exact mul_le_mul_of_nonneg_right (by linarith only [hd,tail_bound θ hl ht]) (by positivity)

end Kpz.Profile.UniformColour.Certificate.Angular
