module

public import Squeezing.MixedNoiseBinomial
public import Squeezing.MixedLimit

@[expose] public section

/-!
# The cubic term in the odd binomial sum

For a twist angle $x$ put $u=\sin^2 x$. Retaining the terms of
degree one and three in the odd part of the binomial expansion
bounds the determinant at every angle. The cubic term gives the
curvature cost at the optimal time.
-/

noncomputable section
namespace Squeezing.Mixed.Optimal

def pairs (n : ℕ) := (n:ℝ)*(n-1)/2
def triples (n : ℕ) := (n:ℝ)*(n-1)*(n-2)/6

theorem counts_nonnegative (n : ℕ) : 0 ≤ pairs n ∧ 0 ≤ triples n := by
  match n with
  | 0 => norm_num [pairs,triples]
  | 1 => norm_num [pairs,triples]
  | k+2 =>
    have h₁ : 0 ≤ (k:ℝ)+2-1 := by linarith only [Nat.cast_nonneg (α:=ℝ) k]
    have h₂ : 0 ≤ (k:ℝ)+2-2 := by simp
    unfold pairs triples
    push_cast
    constructor <;> positivity

theorem parity (n : ℕ) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (1+pairs n*u^2)*(1-u)^n ≤ (1+(1-2*u)^n)/2 ∧
    (n*u+triples n*u^3)*(1-u)^n ≤ (1-(1-2*u)^n)/2 := by
  have hv := sub_nonneg.mpr hu'
  induction n with
  | zero => norm_num [pairs,triples]
  | succ n ih =>
    obtain ⟨hp,ht⟩ := counts_nonnegative n
    have h₁ : pairs (n+1) = pairs n + n := by unfold pairs; push_cast; ring
    have h₂ : triples (n+1) = triples n + pairs n := by unfold pairs triples; push_cast; ring
    rw [h₁,h₂,pow_succ (1-u) n,pow_succ (1-2*u) n,Nat.cast_succ]
    constructor
    · have h : 0 ≤ (n*u^3+triples n*u^4)*(1-u)^n := by positivity
      linear_combination (1-u)*ih.1 + u*ih.2 + h
    · have h : 0 ≤ (u^2+pairs n*u^4)*(1-u)^n := by positivity
      linear_combination u*ih.1 + (1-u)*ih.2 + h

theorem determinant_lower (n : ℕ) {p : ℝ} (hp : p^2 ≤ 1) (x : ℝ) :
    (Real.cos x^(n+1))^2 * (1+((n:ℝ)+1)*p^2*triples n*(Real.sin x^2)^3) ≤
      determinant n p x := by
  let u := Real.sin x^2
  have hu : 0 ≤ u := sq_nonneg _
  have hc : Real.cos x^2 = 1-u := Real.cos_sq' _
  have hu' : u ≤ 1 := by linarith only [hc,sq_nonneg (Real.cos x)]
  have hv := sub_nonneg.mpr hu'
  have he : Real.cos (2*x) = 1-2*u := by rw [Real.cos_two_mul',hc]; ring
  have h₁ := (parity n hu hu').2
  have h₂ := MixedNoise.zero_terms n hu hu'
  have h₃ := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ ((n:ℝ)+1)*u*(1-u)^n by positivity)
  have ha : (Real.cos x^n)^2 = (1-u)^n := by
    rw [←pow_mul,Nat.mul_comm,pow_mul,hc]
  have hb : (Real.cos x^(n+1))^2 = (1-u)^(n+1) := by
    rw [←pow_mul,Nat.mul_comm,pow_mul,hc]
  have ht := (counts_nonnegative n).2
  have h₄ : 0 ≤ ((n:ℝ)+1)*p^2*triples n*u^4*(1-u)^n := by positivity
  rw [determinant,excess,shear,he,mul_pow,ha,mul_pow,hb,show Real.sin x^2 = u from rfl]
  rw [pow_succ (1-u) n] at h₂ ⊢
  linear_combination h₂ + h₃ + (((n:ℝ)+1)*p^2)*h₁ + h₄

theorem shear_upper (n : ℕ) (p x : ℝ) :
    shear n p x^2 ≤ ((n:ℝ)+1)^2 * p^2 * Real.sin x^2 := by
  have hh := pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one x) (n:=n)
  rw [←abs_pow] at hh
  have hu := pow_le_one₀ (abs_nonneg _) hh (n:=2)
  rw [sq_abs] at hu
  rw [shear,mul_pow,mul_pow,mul_pow]
  exact mul_le_of_le_one_right (by positivity) hu

end Squeezing.Mixed.Optimal
