module

public import Squeezing.MixedNoiseWitness
public import Squeezing.MixedLimit

@[expose] public section

/-!
# Joint expansion of the determinant near the cubic time scale

We separate the undisturbed determinant from the extra variance due
to random rotation before taking limits. This avoids subtracting two
large terms whose leading contributions cancel when the rotation
noise is small.
-/

noncomputable section
namespace Squeezing.MixedNoise

open Mixed Filter OAT CubicTime
open scoped Topology NNReal

def response (d : ℝ) := if d = 0 then 1 else (1-Real.exp (-d))/d

theorem response_identity (d : ℝ) : d * response d = 1-Real.exp (-d) := by
  by_cases hd : d = 0
  · simp [hd]
  · rw [response,ite_eq_right hd,mul_div_cancel₀ _ hd]

theorem response_bounds {d : ℝ} (hd : 0 ≤ d) :
    Real.exp (-d) ≤ response d ∧ response d ≤ 1 := by
  rcases hd.eq_or_lt with h|h
  · simp [←h,response]
  have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp d) (Real.exp_pos (-d)).le
  rw [←Real.exp_add,neg_add_cancel,Real.exp_zero] at ht
  rw [response,ite_eq_right h.ne',le_div_iff₀ h,div_le_iff₀ h]
  constructor <;> linarith only [ht,Real.add_one_le_exp (-d)]

theorem expansion (n : ℕ) (p x d : ℝ) :
    det n p x d = 1 + Real.exp (-d) * (determinant n p x - 1) +
      ((n:ℝ)+1)*p^2*d*response d*((1+Real.exp (-d)*Real.cos (2*x)^n)/2) := by
  rw [mul_assoc _ d,response_identity,det,shear,mul_pow,attenuation_sq,
    determinant,excess,Mixed.excess,←attenuation_four]
  ring

variable {μ P C z : ℕ → ℝ} {D : ℕ → ℝ≥0} {p a c l b : ℝ}

theorem small_variance (h : Window μ a) (hC : Tendsto C atTop (𝓝 c))
    (hD : ∀ n, (D n:ℝ) = C n * particles n * μ n^2) :
    Tendsto (fun n => (D n:ℝ)) atTop (𝓝 0) := by
  unfold Window at h
  have ht := (hC.mul (h.pow 2)).mul inverse_limit
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards with n
  have hs := scale_positive n
  rw [hD,←scale_cube]
  field_simp

theorem exp_limit (hD : Tendsto (fun n => (D n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => Real.exp (-(D n:ℝ))) atTop (𝓝 1) := by
  simpa only [neg_zero,Real.exp_zero] using! hD.neg.rexp

theorem response_limit (hD : Tendsto (fun n => (D n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => response (D n)) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (exp_limit hD) tendsto_const_nhds
  · exact fun n => (response_bounds (D n).2).1
  · exact fun n => (response_bounds (D n).2).2

theorem contrast_limit (h : Window μ a) (hP : Tendsto P atTop (𝓝 p))
    (hD : Tendsto (fun n => (D n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => contrast n (P n) (μ n) (D n)) atTop (𝓝 p) := by
  simpa only [contrast,attenuation,neg_zero,zero_div,Real.exp_zero,one_mul] using!
    (hD.neg.div_const 2).rexp.mul (h.contrast hP)

theorem determinant_limit (h : Window μ a) (ha : 0 < a) (hP : Tendsto P atTop (𝓝 p)) :
    Tendsto (fun n => determinant n (P n) (μ n)) atTop (𝓝 (1+p^2*a^6/6)) := by
  have ht := ((hP.pow 2).mul ((h.determinant_limit ha 1).sub_const 1)).const_add 1
  rw [show (1:ℝ)+p^2*(1+1^2*a^6/6-1) = 1+p^2*a^6/6 by ring] at ht
  apply ht.congr'
  filter_upwards with n
  unfold determinant Mixed.excess Mixed.shear
  ring

theorem pair_limit (h : Window μ a) (hD : Tendsto (fun n => (D n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => (1+Real.exp (-(D n:ℝ))*Real.cos (2*μ n)^n)/2) atTop (𝓝 1) := by
  have hg : Window (fun n => 2*μ n) (2*a) := by
    unfold Window at *
    apply (h.const_mul 2).congr'
    filter_upwards with n
    ring
  have ht := (((exp_limit hD).mul (hg.cosine id (by intro n; simp))).const_add 1).div_const 2
  norm_num only [id_eq,one_mul] at ht
  exact ht

theorem extra_limit (h : Window μ a) (hP : Tendsto P atTop (𝓝 p))
    (hC : Tendsto C atTop (𝓝 c)) (hD : ∀ n, (D n:ℝ) = C n * particles n * μ n^2)
    (hb : Tendsto (fun n => z n*C n) atTop (𝓝 b)) :
    Tendsto (fun n => z n/scale n^2 * (((n:ℝ)+1)*P n^2*(D n:ℝ)*response (D n)*
      ((1+Real.exp (-(D n:ℝ))*Real.cos (2*μ n)^n)/2))) atTop (𝓝 (b*(p*a)^2)) := by
  have hd := small_variance h hC hD
  have hp := pair_limit h hd
  unfold Window at h
  have ht := ((((hb.mul (fraction_limit 1)).mul (hP.pow 2)).mul (h.pow 2)).mul
    (response_limit hd)).mul hp
  rw [show b*1*p^2*a^2*1*1 = b*(p*a)^2 by ring] at ht
  apply ht.congr'
  filter_upwards with n
  have hs := scale_positive n
  rw [fraction,hD,←scale_cube]
  field_simp

theorem scaled_det_limit (h : Window μ a) (ha : 0 < a) (hP : Tendsto P atTop (𝓝 p))
    (hC : Tendsto C atTop (𝓝 c)) (hD : ∀ n, (D n:ℝ) = C n * particles n * μ n^2)
    (hl : Tendsto (fun n => z n/scale n^2) atTop (𝓝 l))
    (hb : Tendsto (fun n => z n*C n) atTop (𝓝 b)) :
    Tendsto (fun n => z n/scale n^2 * det n (P n) (μ n) (D n)) atTop
      (𝓝 (l*(1+p^2*a^6/6)+b*(p*a)^2)) := by
  have hs := exp_limit (small_variance h hC hD)
  have ht := (hl.mul ((hs.mul ((determinant_limit h ha hP).sub_const 1)).const_add 1)).add
    (extra_limit h hP hC hD hb)
  rw [one_mul,show (1:ℝ)+(1+p^2*a^6/6-1) = 1+p^2*a^6/6 by ring] at ht
  apply ht.congr'
  filter_upwards with n
  rw [expansion,←mul_add]


theorem inverse_square : Tendsto (fun n => 1 / scale n^2) atTop (𝓝 0) := by
  simpa only [one_div,inv_pow,zero_pow (by decide : 2 ≠ 0)] using! inverse_limit.pow 2

theorem diagonal_limit (h : Window μ a) (ha : 0 < a) (hP : Tendsto P atTop (𝓝 p))
    (hC : Tendsto C atTop (𝓝 c)) (hD : ∀ n, (D n:ℝ) = C n * particles n * μ n^2)
    (k : ℝ) :
    Tendsto (fun n => (k+excess n (P n) (μ n) (D n))/scale n^2) atTop
      (𝓝 ((1+c)*(p*a)^2)) := by
  have hs := exp_limit (small_variance h hC hD)
  have hd := scaled_det_limit (z:=fun _ => 1) h ha hP hC hD inverse_square
    (by simpa only [one_mul] using! hC)
  have ht := ((inverse_square.const_mul (k-1)).add hd).add
    (hs.mul ((hP.mul (h.shear_limit ha 1)).pow 2))
  rw [show (k-1)*0+(0*(1+p^2*a^6/6)+c*(p*a)^2)+1*(p*(1*a))^2 = (1+c)*(p*a)^2 by ring] at ht
  apply ht.congr'
  filter_upwards with n
  rw [det,shear,mul_pow,attenuation_sq]
  unfold Mixed.shear
  ring

end Squeezing.MixedNoise
