module

public import Kpz.Profile.WaveUniformLarge

/-!
# Explicit costs for the centred measurements

The first error enters quadratically. When deriving the power bound we
therefore multiply each of the first two errors by the square root of
the common factor. A tangent estimate for the exponential bounds the
remaining products of powers and logarithms on a whole half-line.
-/

@[expose] public section

noncomputable section

open Real

namespace Kpz.Profile.UniformColour.Certificate

variable {N : ℕ} {d : ℝ}

/-- Lower bound for the exponential on a fractional part of a decimal exponent. -/
def expMinorant (u : ℝ) : ℝ := (1 + u/32 + (u/32)^2/2)^32

lemma expMinorant_le {u : ℝ} (hu : 0 ≤ u) : expMinorant u ≤ exp u := by
  have hp := Real.quadratic_le_exp_of_nonneg (show 0 ≤ u/32 by positivity)
  refine (pow_le_pow_left₀ (by positivity) hp 32).trans_eq ?_
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma Threshold.power_floor (hd : Threshold N d) (k : ℕ) {p : ℝ}
    (hp : 0 ≤ p) (hk : (k:ℝ) ≤ p * N) :
    10^k * expMinorant (2.3 * (p*N-k)) ≤ d^p := by
  have h := mul_le_mul_of_nonneg_right log_ten_lower (sub_nonneg.mpr hk)
  have he : (10:ℝ)^k = exp (k * log 10) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  refine (mul_le_mul_of_nonneg_left (expMinorant_le (by linarith only [hk] :
    0 ≤ 2.3*(p*N-k))) (by positivity : 0 ≤ (10:ℝ)^k)).trans ?_
  rw [he,← Real.exp_add, Real.rpow_def_of_pos hd.positive, Real.exp_le_exp]
  linarith only [h, mul_le_mul_of_nonneg_left hd.height hp]

/-- One numerical inequality at the threshold suffices for the whole interval. -/
lemma Threshold.linear (hd : Threshold N d) (k : ℕ) {p a b C : ℝ}
    (hp : 0 ≤ p) (hk : (k:ℝ) ≤ p*N)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ C)
    (hs : a ≤ (a*(N*2.303)+b)*p)
    (h : a*(N*2.303)+b ≤ C * (10^k * expMinorant (2.3 * (p*N-k)))) :
    a*log d+b ≤ C*d^p := by
  set A := a*(N*2.303)+b
  let x := (N:ℝ)*log 10
  have hA : 0 ≤ A := by unfold A; positivity
  have h₀ : a*x+b ≤ A := add_le_add_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left log_ten_upper (by positivity)) ha) _
  have ht : 0 ≤ log d-x := sub_nonneg.mpr hd.height
  have hl : A ≤ C * exp (x*p) := by
    have h' : Threshold N (exp x) := ⟨Real.exp_pos _, by rw [Real.log_exp]⟩
    have hh := h'.power_floor k hp hk
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp] at hh
    exact h.trans (mul_le_mul_of_nonneg_left hh hc)
  calc
    _ ≤ A * ((log d-x)*p+1) := by
      linarith only [h₀,mul_le_mul_of_nonneg_right hs ht]
    _ ≤ A * exp ((log d-x)*p) := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hA
    _ ≤ C * exp (x*p) * exp ((log d-x)*p) :=
      mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le
    _ = C * d^p := by
      rw [mul_assoc,← Real.exp_add,Real.rpow_def_of_pos hd.positive]
      congr 2
      ring

namespace Price

/-- Cost of the first ratio of phases. -/
def first (d : ℝ) : ℝ := (0.0425 * log d + 22.39) * d^(-(2/135:ℝ))
/-- Cost of the second ratio of phases. -/
def second (d : ℝ) : ℝ := (0.068 * log d + 27) * d^(-(4/189:ℝ))
/-- Cost of replacing the three-step product by the phase at the intermediate step. -/
def third (d : ℝ) : ℝ := (0.13 * log d + 29.2) * d^(-(2/81:ℝ)) +
  (0.45 * log d + 12) * d^(-(1/27:ℝ))

def clock (d : ℝ) : ℝ := 8*d^(-(1/40:ℝ))

def intermediate (d : ℝ) : ℝ := 350*d^(-(7/250:ℝ))

def lengthError (d e : ℝ) : ℝ := e*d^(-(1/54:ℝ))

def height (d e : ℝ) : ℝ := clock d + 4*first d^2 +
  6*first d * second d + 7 * lengthError d e

def phase (d : ℝ) : ℝ := third d + intermediate d

def total (d e : ℝ) : ℝ := 2*height d e + (7.2+200*e)*phase d

lemma nonneg (hd : Large d) {e : ℝ} (he : 0 ≤ e) :
    0 ≤ clock d ∧ 0 ≤ height d e ∧ 0 ≤ phase d ∧ 0 ≤ first d ∧ 0 ≤ second d := by
  have h₀ := hd.positive
  have hl := Real.log_nonneg hd.one
  unfold height phase intermediate clock lengthError first second third
  refine ⟨?_,?_,?_,?_,?_⟩ <;> positivity

lemma linear_price (hd : Threshold N d) (k : ℕ) {p a b C q : ℝ}
    (hp : 0 ≤ p-q) (hk : (k:ℝ) ≤ (p-q)*N)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ C)
    (hs : a ≤ (a*(N*2.303)+b)*(p-q))
    (h : a*(N*2.303)+b ≤ C * (10^k * expMinorant (2.3 * ((p-q)*N-k)))) :
    (a*log d+b)*d^(-p) ≤ C*d^(-q) := by
  have h' := hd.linear k hp hk ha hb hc hs h
  have h₀ := hd.positive
  refine (mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ d^(-p))).trans_eq ?_
  rw [mul_assoc,← Real.rpow_add h₀,show p-q+-p = -q by ring]

lemma constant_price (hd : Threshold N d) (k : ℕ) {p b C q : ℝ}
    (hp : 0 ≤ p-q) (hk : (k:ℝ) ≤ (p-q)*N)
    (hb : 0 ≤ b) (hc : 0 ≤ C)
    (h : b ≤ C * (10^k * expMinorant (2.3 * ((p-q)*N-k)))) :
    b*d^(-p) ≤ C*d^(-q) := by
  simpa only [zero_mul, zero_add] using
    linear_price hd k (a := 0) (b := b) hp hk le_rfl hb hc
      (by rw [zero_mul,zero_add]; exact mul_nonneg hb hp)
      (by rwa [zero_mul,zero_add])

private lemma combine (hd : Large d) {e q b₁ b₂ b₃ b₄ b₅ b₆ b₇ C : ℝ} (he : 0 ≤ e)
    (h₁ : first d ≤ b₁*d^(-(q/2)))
    (h₂ : second d ≤ b₂*d^(-(q/2)))
    (h₃ : (0.13*log d + 29.2) * d^(-(2/81:ℝ)) ≤ b₃*d^(-q))
    (h₄ : (0.45*log d + 12) * d^(-(1/27:ℝ)) ≤ b₄*d^(-q))
    (h₅ : clock d ≤ b₅*d^(-q))
    (h₆ : 350*d^(-(7/250:ℝ)) ≤ b₆*d^(-q))
    (h₇ : lengthError d e ≤ b₇*d^(-q))
    (h : 2*(b₅+4*b₁^2+6*b₁*b₂+7*b₇)+(7.2+200*e)*(b₃+b₄+b₆) ≤ C) :
    total d e ≤ C*d^(-q) := by
  have h₀ := hd.positive
  obtain ⟨_,_,_,hf,hs⟩ := nonneg hd he
  have hm := mul_le_mul h₁ h₂ hs (hf.trans h₁)
  have hh := pow_le_pow_left₀ hf h₁ 2
  have ht : d^(-(q/2))*d^(-(q/2)) = d^(-q) := by
    rw [← Real.rpow_add h₀,show -(q/2)+-(q/2) = -q by ring]
  rw [mul_mul_mul_comm,ht] at hm
  rw [mul_pow, pow_two (d^(-(q/2))),ht] at hh
  unfold total height phase intermediate third
  have hp := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₃ h₄) h₆)
    (show 0 ≤ 7.2+200*e by positivity)
  linarith only [hm,hh,hp,h₅,h₇,
    mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ d^(-q))]

set_option maxHeartbeats 1200000 in
theorem small (hd : Large d) : total d 0.0001 ≤ 0.00155 := by
  have h : total d 0.0001 ≤ 0.00155*d^(-(0:ℝ)) := by
    refine combine hd (b₁ := 0.0093) (b₂ := 0.00034) (b₃ := 0.00007)
      (b₄ := 0.0000002) (b₅ := 0.0000046) (b₆ := 0.000035) (b₇ := 0.000000003)
      (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num)
    · exact linear_price hd 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num [expMinorant])
    · exact linear_price hd 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num [expMinorant])
    · exact linear_price hd 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num [expMinorant])
    · exact linear_price hd 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num [expMinorant])
    · exact constant_price hd 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [expMinorant])
    · exact constant_price hd 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [expMinorant])
    · exact constant_price hd 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [expMinorant])
  simpa using h

set_option maxHeartbeats 1200000 in
theorem wide (hd : Wide d) : total d 0.02 ≤ radius d := by
  have hp : Large d := hd.weaken (by decide)
  unfold radius
  rw [← one_mul (d^(-(1/64:ℝ)))]
  refine combine hp (b₁ := 0.1) (b₂ := 0.0005) (b₃ := 0.036) (b₄ := 0.000002)
    (b₅ := 0.0015) (b₆ := 0.005) (b₇ := 0.0014) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num)
  · exact linear_price hd 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [expMinorant])
  · exact linear_price hd 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [expMinorant])
  · exact linear_price hd 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [expMinorant])
  · exact linear_price hd 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [expMinorant])
  · exact constant_price hd 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expMinorant])
  · exact constant_price hd 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expMinorant])
  · exact constant_price hd 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expMinorant])

lemma first_bound (hd : Large d) :
    (longStep d)^(2/5:ℝ) *
      (1.275/2 * (1.8*(log d/27)+log 180+16) + 0.55*2^4) ≤ first d := by
  have h₀ := hd.positive
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<180)
    (show (180:ℝ) ≤ 2*10^2 by norm_num)
  rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow] at hl
  push_cast at hl
  rw [longStep, ← Real.rpow_mul h₀.le,show -(1/27:ℝ)*(2/5) = -(2/135) by norm_num,
    mul_comm,first]
  exact mul_le_mul_of_nonneg_right (by
    linarith only [log_ten_upper,hl,Real.log_two_lt_d9]) (by positivity)

lemma second_bound (hd : Large d) :
    (longStep d)^(4/7:ℝ) *
      (1.275/1.5 * ((15/7)*(log d/27)+log 225+16) + 0.7*1.5^6) ≤ second d := by
  have h₀ := hd.positive
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<225)
    (show (225:ℝ) ≤ 10^3/2^2 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_pow,Real.log_pow] at hl
  push_cast at hl
  rw [longStep, ← Real.rpow_mul h₀.le,show -(1/27:ℝ)*(4/7) = -(4/189) by norm_num,
    mul_comm,second]
  exact mul_le_mul_of_nonneg_right (by
    linarith only [log_ten_upper,hl,Real.log_two_gt_d9,hd.log_bound]) (by positivity)

lemma third_bound (hd : Large d) :
    (longStep d)^(2/3:ℝ) *
      (1.275/1.4 * ((23/6)*(log d/27)+log 98+16) + 0.7*1.4^8) +
      12*(1+log d/27)*longStep d ≤ third d := by
  have h₀ := hd.positive
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<98)
    (show (98:ℝ) ≤ 10^2 by norm_num)
  rw [Real.log_pow] at hl
  push_cast at hl
  rw [longStep, ← Real.rpow_mul h₀.le,show -(1/27:ℝ)*(2/3) = -(2/81) by norm_num,
    mul_comm (d^(-(2/81:ℝ))),third]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (by linarith only [log_ten_upper,hl,hd.log_bound]) (by positivity))
    (mul_le_mul_of_nonneg_right (by linarith only [hd.log_bound]) (by positivity))

end Price

end Kpz.Profile.UniformColour.Certificate
