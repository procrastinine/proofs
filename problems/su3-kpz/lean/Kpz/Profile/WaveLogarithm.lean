import Kpz.Profile.WaveTesting

/-!
# The logarithmic potential for absorption

A single tangent inequality keeps a gain from the weighted second
moment, even when the Casimir changes by a large factor. At small
Casimir this term yields the decrease, while at large Casimir the
quadratic drift alone suffices.
-/
noncomputable section
open Real
namespace Kpz.Profile.Casimir

lemma log_ratio_bound {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log y - log x ≤ (y-x)/x - ((y-x)^2/(x+y))/(2*x) := by
  have hr : 0 < y/x := by positivity
  have h := log_le_sub_one_of_pos (sqrt_pos.mpr hr)
  rw [log_sqrt hr.le] at h
  rw [← log_div hy.ne' hx.ne']
  have he : (y-x)/x - ((y-x)^2/(x+y))/(2*x) =
      y/x-1 - (y/x-1)^2/(2*(1+y/x)) := by field_simp
  rw [he]
  refine (show log (y/x) ≤ 2*(√(y/x)-1) by linarith only [h]).trans ?_
  rw [← sq_sqrt hr.le,sqrt_sq (sqrt_nonneg _)]
  field_simp
  nlinarith only [sq_nonneg ((√(y/x)-1)^2)]

variable {ι : Type*} [Fintype ι] {p v : ι → ℝ} {d W c : ℝ}

lemma weighted_tangent (hc : 0 ≤ c) (hp : ∀ i, 0 ≤ p i) (hv : ∀ i, 0 ≤ v i)
    (hs : ∑ i, p i = 1) (hm : ∑ i, p i * v i = c-c^2/(d*W^2)) :
    (∑ i, p i*log (1+v i)) - log (1+c) ≤
      -(c^2/(d*W^2))/(1+c) - weightedVariance p v c/(2*(1+c)) := by
  have hl (i) : p i*(log (1+v i) - log (1+c)) ≤
      p i*(v i-c)/(1+c) - (p i*(v i-c)^2/(2+c+v i))/(2*(1+c)) := by
    have h := log_ratio_bound (by positivity : 0 < 1+c)
      (by have := hv i; positivity : 0 < 1+v i)
    rw [show 1+v i-(1+c)=v i-c by ring,show 1+c+(1+v i)=2+c+v i by ring] at h
    apply (mul_le_mul_of_nonneg_left h (hp i)).trans_eq
    ring
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_div,hs,hm,one_mul] at h
  unfold weightedVariance
  convert h using 1
  ring

private lemma scaled_decrease {V : ℝ} (hd : 1 ≤ d) (hw : 0 < W) (hc : 1/2 ≤ c)
    (hV : 0 ≤ V) (ht : d^2 ≤ W → 8*d*c ≤ W → c^2 ≤ d^3*W*(1+c)*V) :
    1 ≤ 24*d^3*W*((c^2/(d*W^2))/(1+c)+V/(2*(1+c))) := by
  have hp : 0 < c := by linarith
  have hx : 1+c ≤ 3*c := by linarith
  have hd' : 0 < d := by positivity
  have hm : W*(1+c) ≤ 24*d^2*c^2 ∨ 1+c ≤ 12*d^3*W*V := by
    by_cases h₀ : W ≤ d^2
    · left
      refine (mul_le_mul h₀ hx (by positivity) (sq_nonneg d)).trans ?_
      nlinarith only [mul_le_mul_of_nonneg_left hc
        (by positivity : 0 ≤ d^2*c),show 0 ≤ d^2*c by positivity]
    by_cases h₁ : W ≤ 8*d*c
    · left
      refine (mul_le_mul h₁ hx (by positivity) (by positivity)).trans ?_
      nlinarith only [mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ d*c^2)]
    right
    apply le_of_mul_le_mul_left _ (show 0 < 1+c by positivity)
    nlinarith only [pow_le_pow_left₀ (by positivity) hx 2,
      ht (le_of_not_ge h₀) (le_of_not_ge h₁),sq_nonneg c]
  have he : 24*d^3*W*((c^2/(d*W^2))/(1+c)+V/(2*(1+c))) =
      (24*d^2*c^2 + W*(12*d^3*W*V))/(W*(1+c)) := by field_simp; ring
  rw [he,le_div_iff₀ (by positivity),one_mul]
  rcases hm with h|h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  · exact (mul_le_mul_of_nonneg_left h hw.le).trans (le_add_of_nonneg_left (by positivity))

/-- The potential vanishes on the scalar sector. -/
def logPotential (d W c : ℝ) := 24*d^3*W*log (1+c)

lemma logPotential_nonneg (hd : 1 ≤ d) (hw : 0 < W) (hc : 0 ≤ c) :
    0 ≤ logPotential d W c := by
  have h := log_nonneg (show 1 ≤ 1+c by linarith)
  unfold logPotential
  positivity

@[simp] lemma logPotential_zero (d W : ℝ) : logPotential d W 0 = 0 := by
  simp [logPotential]

/-- The first-step inequality follows from the exact mean and the
weighted variance estimate. No properties of adjacent sectors enter. -/
theorem logPotential_decrease (hd : 1 ≤ d) (hw : 0 < W) (hc : 1/2 ≤ c)
    (hp : ∀ i, 0 ≤ p i) (hv : ∀ i, 0 ≤ v i) (hs : ∑ i, p i = 1)
    (hm : ∑ i, p i * v i = c-c^2/(d*W^2))
    (ht : d^2 ≤ W → 8*d*c ≤ W → c^2 ≤ d^3*W*(1+c)*weightedVariance p v c) :
    1 + ∑ i, p i * logPotential d W (v i) ≤ logPotential d W c := by
  have hp' : 0 ≤ c := by linarith
  have h := scaled_decrease hd hw hc (weightedVariance_nonneg hp' hp hv) ht
  have hl := mul_le_mul_of_nonneg_left (weighted_tangent hp' hp hv hs hm)
    (by positivity : 0 ≤ 24*d^3*W)
  simp only [logPotential,mul_left_comm (p _) (24*d^3*W),← Finset.mul_sum]
  rw [neg_div,← neg_add',mul_neg,mul_sub] at hl
  linarith only [h,hl]

end Kpz.Profile.Casimir
