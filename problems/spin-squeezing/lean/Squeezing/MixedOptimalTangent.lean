module

public import Squeezing.MixedOptimalBinomial

@[expose] public section

/-!
# A uniform lower bound at the optimal cubic coefficient

A tangent inequality for $1+p^2z^3/6$ at $z=(3/p^2)^{1/3}$ controls
the shear for every $z\ge0$. We apply it at $z=N^{4/3}\sin^2x$.
The finite-size factor is the fourth falling factorial divided by
$N^4$ and tends to one.
-/

noncomputable section
namespace Squeezing.Mixed.Optimal

open CubicTime OAT Filter
open scoped Topology

def angle (p : ℝ) := (3/p^2)^(1/6:ℝ)
def minimum (p : ℝ) := coefficient p (angle p)
def weight (n : ℕ) := 6*((n:ℝ)+1)*triples n/scale n^12
def floor (n : ℕ) (p : ℝ) := weight n*minimum p/(scale n^2+2*minimum p*p^2)

variable {p : ℝ}

theorem angle_pos (hp : 0 < p) : 0 < angle p := by unfold angle; positivity

theorem angle_six (hp : 0 < p) : p^2 * angle p^6 = 3 := by
  rw [angle,←Real.rpow_mul_natCast (by positivity)]
  norm_num
  field_simp

theorem minimum_pos (hp : 0 < p) : 0 < minimum p := coefficient_pos hp (angle_pos hp)

theorem minimum_eq (hp : 0 < p) : minimum p*p^4 = p^2*angle p^4/2 := by
  have ha := angle_pos hp
  rw [minimum,coefficient]
  field_simp
  linarith only [angle_six hp]

theorem tangent (hp : 0 < p) {z : ℝ} (hz : 0 ≤ z) :
    minimum p*p^4*z ≤ 1+p^2*z^3/6 := by
  rw [minimum_eq hp]
  have h : 0 ≤ p^2*(z-angle p^2)^2*(z+2*angle p^2) := by positivity
  linear_combination h/6 + (angle_six hp)/3

theorem weight_nonnegative (n : ℕ) : 0 ≤ weight n := by
  have ht := (counts_nonnegative n).2
  unfold weight
  positivity

theorem weight_le (n : ℕ) : weight n ≤ 1 := by
  have hs := scale_positive n
  rw [weight,div_le_iff₀ (by positivity),one_mul,
    show scale n^12 = ((n:ℝ)+2)^4 by
      rw [show (12:ℕ) = 3*4 by decide,pow_mul,scale_cube,particles]]
  match n with
  | 0 => norm_num [triples]
  | 1 => norm_num [triples]
  | k+2 =>
    unfold triples
    push_cast
    ring_nf
    nlinarith only [Nat.cast_nonneg (α:=ℝ) k,sq_nonneg (k:ℝ),
      pow_nonneg (Nat.cast_nonneg (α:=ℝ) k) 3]

theorem weight_limit : Tendsto weight atTop (𝓝 1) := by
  have h := (((fraction_limit 1).mul (fraction_limit 0)).mul
    (fraction_limit (-1))).mul (fraction_limit (-2))
  rw [one_mul,one_mul,one_mul] at h
  apply h.congr'
  filter_upwards with n
  unfold fraction weight triples
  ring

theorem shear_tangent (hp : 0 < p) (n : ℕ) (x : ℝ) :
    weight n * minimum p * p^2 * shear n p x^2 ≤
      scale n^2 * (1+((n:ℝ)+1)*p^2*triples n*(Real.sin x^2)^3) := by
  have hs := scale_positive n
  have hm := minimum_pos hp
  have hw := weight_nonnegative n
  have hn : (n:ℝ)+1 ≤ scale n^3 := by rw [scale_cube,particles]; linarith
  have h₁ := pow_le_pow_left₀ (by positivity) hn 2
  have h₂ := tangent hp (show 0 ≤ scale n^4*Real.sin x^2 by positivity)
  have he : weight n * scale n^12 = 6*((n:ℝ)+1)*triples n := by
    rw [weight,div_mul_cancel₀ _ (by positivity)]
  linear_combination
    (weight n*minimum p*p^2)*shear_upper n p x +
    (weight n*minimum p*p^4*Real.sin x^2)*h₁ +
    (weight n*scale n^2)*h₂ + scale n^2*weight_le n +
    (scale n^2*p^2*(Real.sin x^2)^3/6)*he

theorem floor_limit (hp : 0 < p) :
    Tendsto (fun n => scale n^2*floor n p) atTop (𝓝 (minimum p)) := by
  have hu := ((inverse_limit.pow 2).const_mul (2*minimum p*p^2)).const_add 1
  rw [zero_pow (by decide : 2≠0),mul_zero,add_zero] at hu
  have h := (weight_limit.mul_const (minimum p)).div hu one_ne_zero
  rw [one_mul,div_one] at h
  apply h.congr'
  filter_upwards with n
  have hs := scale_positive n
  have hm := minimum_pos hp
  rw [Pi.div_apply,floor]
  field_simp

end Squeezing.Mixed.Optimal
