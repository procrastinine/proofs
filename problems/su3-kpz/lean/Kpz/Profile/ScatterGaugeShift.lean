import Kpz.Profile.ScatterCircle

/-!
# Changing the spectral origin

The two zeros of a row factor transform by the same fractional
linear map. Their difference gives the infinitesimal rotation
within a plane.
-/

noncomputable section
open Matrix
open scoped ComplexConjugate
namespace Kpz.Profile.Gauge

def divisor (a : RowLabel) (t : ℝ) := (1+t*a.v)^2 + (t*a.r/2)^2

lemma divisor_pos (a : RowLabel) (t : ℝ) : 0 < divisor a t := by
  by_cases he : t = 0
  · simp [he,divisor]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _)
    (sq_pos_of_ne_zero (div_ne_zero (mul_ne_zero he a.positive.ne') (by norm_num)))

def moved (a : RowLabel) (t : ℝ) : RowLabel where
  v := (a.v+t*(a.v^2+a.r^2/4))/divisor a t
  r := a.r/divisor a t
  positive := div_pos a.positive (divisor_pos _ _)

lemma moved_continuous_v (a : RowLabel) : Continuous fun t => (moved a t).v := by
  unfold moved
  exact (by fun_prop : Continuous fun t => a.v+t*(a.v^2+a.r^2/4)).div
    (by unfold divisor;fun_prop) (fun t => (divisor_pos a t).ne')

lemma moved_continuous_r (a : RowLabel) : Continuous fun t => (moved a t).r := by
  exact continuous_const.div (by unfold divisor;fun_prop : Continuous (divisor a))
    (fun t => (divisor_pos a t).ne')

def first (a : RowLabel) (t : ℝ) := 1-(t:ℂ)*a.lower
def second (a : RowLabel) (t : ℝ) := 1-(t:ℂ)*a.upper

lemma lower_conj (a : RowLabel) : conj a.lower = a.upper := by
  simp [RowLabel.upper,RowLabel.lower,map_ofNat,neg_div]

lemma first_conj (a : RowLabel) (t : ℝ) : conj (first a t) = second a t := by
  simp [first,second,lower_conj]

lemma factors (a : RowLabel) (t : ℝ) : first a t * second a t = (divisor a t : ℂ) := by
  unfold first second divisor RowLabel.lower RowLabel.upper
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

lemma first_ne (a : RowLabel) (t : ℝ) : first a t ≠ 0 :=
  left_ne_zero_of_mul (by rw [factors];exact Complex.ofReal_ne_zero.mpr (divisor_pos _ _).ne')

lemma second_ne (a : RowLabel) (t : ℝ) : second a t ≠ 0 :=
  right_ne_zero_of_mul (by rw [factors];exact Complex.ofReal_ne_zero.mpr (divisor_pos _ _).ne')

lemma moved_first (a : RowLabel) (t : ℝ) : (moved a t).lower = a.lower / first a t := by
  apply (eq_div_iff (first_ne _ _)).mpr
  apply mul_right_cancel₀ (second_ne a t)
  rw [mul_assoc,factors]
  simp only [RowLabel.lower,second,RowLabel.upper,moved]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (divisor_pos a t).ne']
  ring_nf
  simp only [Complex.I_sq]
  ring

lemma moved_second (a : RowLabel) (t : ℝ) : (moved a t).upper = a.upper / second a t := by
  rw [←lower_conj,moved_first,map_div₀,lower_conj,first_conj]

def phase (a : RowLabel) (t : ℝ) := first a t / second a t

lemma phase_unit (a : RowLabel) (t : ℝ) : conj (phase a t) * phase a t = 1 := by
  have h : conj (second a t) = first a t := by rw [←first_conj];simp
  rw [phase,map_div₀,first_conj,h]
  field_simp [first_ne a t,second_ne a t]

lemma phase_continuous (a : RowLabel) : Continuous (phase a) := by
  have h (z : ℂ) : Continuous (fun t : ℝ => 1-(t:ℂ)*z) :=
    continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)
  exact (h a.lower).div (h a.upper) (second_ne a)

lemma phase_deriv (a : RowLabel) (t : ℝ) :
    HasDerivAt (phase a) (phase a t * (Complex.I * ((moved a t).r : ℂ))) t := by
  have h (z : ℂ) := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z).const_sub 1
  have hd := (h a.lower).div (h a.upper) (second_ne a t)
  have hp : (Complex.I * ((moved a t).r:ℂ)) =
      (a.upper-a.lower)/(first a t*second a t) := by
    rw [factors,a.root_gap]
    change Complex.I * ((a.r/divisor a t : ℝ):ℂ) = _
    rw [Complex.ofReal_div,mul_div_assoc]
  rw [hp]
  convert hd using 1 <;> try rfl
  simp only [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul]
  change _ = (-a.lower * second a t - first a t * -a.upper) / second a t ^ 2
  rw [phase]
  field_simp [first_ne a t,second_ne a t]
  unfold first second
  ring

lemma width_deriv (a : RowLabel) (t : ℝ) :
    HasDerivAt (fun s => (moved a s).r) (-2*(moved a t).v*(moved a t).r) t := by
  have hd : HasDerivAt (divisor a) (2*(a.v+t*(a.v^2+a.r^2/4))) t := by
    have h₁ := (((hasDerivAt_id' t).mul_const a.v).const_add 1).pow 2
    have h₂ := (((hasDerivAt_id' t).mul_const a.r).div_const 2).pow 2
    convert h₁.add h₂ using 1 <;> try rfl
    norm_num
    ring
  convert (hasDerivAt_const t a.r).div hd (divisor_pos a t).ne' using 1 <;> try rfl
  unfold moved
  ring

end Kpz.Profile.Gauge
