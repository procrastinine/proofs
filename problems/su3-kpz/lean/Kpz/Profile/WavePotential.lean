import Kpz.Profile.WaveLogarithm

/-!
# Uniform contraction of the shifted logarithmic potential

Adding a fixed multiple of the mass outside the scalar sector makes the
potential comparable to that mass from both sides. The additive decrease
then gives a geometric contraction in a single step. Passing to a real
rapidity multiplies the decrease by the common off-diagonal factor.
-/
noncomputable section
open Real
namespace Kpz.Profile.Casimir

variable {d W c a : ℝ}

def potentialScale (d W : ℝ) := 1 + logPotential d W (d*W^2)

def potential (d W c : ℝ) := if c = 0 then 0 else potentialScale d W + logPotential d W c

lemma scale_one (hd : 1 ≤ d) (hw : 0 < W) : 1 ≤ potentialScale d W :=
  le_add_of_nonneg_right (logPotential_nonneg hd hw (by positivity))

lemma scale_pos (hd : 1 ≤ d) (hw : 0 < W) : 0 < potentialScale d W :=
  zero_lt_one.trans_le (scale_one hd hw)

@[simp] lemma potential_zero (d W : ℝ) : potential d W 0 = 0 := by simp [potential]

lemma potential_lower (hd : 1 ≤ d) (hw : 0 < W) (hc : 0 < c) :
    potentialScale d W ≤ potential d W c := by
  rw [potential,ite_eq_right hc.ne']
  exact le_add_of_nonneg_right (logPotential_nonneg hd hw hc.le)

lemma potential_nonneg (hd : 1 ≤ d) (hw : 0 < W) (hc : 0 ≤ c) :
    0 ≤ potential d W c := by
  rcases hc.eq_or_lt with h|h
  · rw [← h,potential_zero]
  exact (scale_pos hd hw).le.trans (potential_lower hd hw h)

lemma potential_upper (hd : 1 ≤ d) (hw : 0 < W) (hc : 0 ≤ c) (hc' : c ≤ d*W^2) :
    potential d W c ≤ 2*potentialScale d W := by
  have h := scale_one hd hw
  rw [potential]
  split
  · positivity
  have he : logPotential d W c ≤ logPotential d W (d*W^2) := by
    unfold logPotential
    exact mul_le_mul_of_nonneg_left (log_le_log (by positivity)
      (add_le_add le_rfl hc')) (by positivity)
  unfold potentialScale
  linarith only [he]

lemma decay_factor (hd : 1 ≤ d) (hw : 0 < W) (ha : a ≤ 1) :
    0 ≤ 1-a/(2*potentialScale d W) := by
  have := scale_one hd hw
  rw [sub_nonneg,div_le_iff₀ (by positivity)]
  linarith

lemma mode_bound (hd : 0 < d) (hw : 0 < W) (hc : 0 ≤ c) (he : 0 ≤ c-c^2/(d*W^2)) :
    c ≤ d*W^2 := by
  rcases hc.eq_or_lt with h|h
  · rw [← h]; positivity
  apply le_of_mul_le_mul_left _ h
  rw [sub_nonneg,div_le_iff₀ (by positivity)] at he
  rwa [← pow_two]

variable {ι : Type*} [Fintype ι] {p p' v : ι → ℝ}

/-- The factor a can be arbitrarily small. No lower bound uniform in
the rapidity is needed. -/
theorem potential_decay (hd : 1 ≤ d) (hw : 0 < W) (hc : 1/2 ≤ c)
    (hp : ∀ i, 0 ≤ p i) (hv : ∀ i, 0 ≤ v i) (hs : ∑ i, p i = 1)
    (hm : ∑ i, p i * v i = c-c^2/(d*W^2))
    (ht : d^2 ≤ W → 8*d*c ≤ W → c^2 ≤ d^3*W*(1+c)*weightedVariance p v c)
    (ha : 0 ≤ a) (hs' : ∑ i, p' i = 1) (he : ∀ i, v i ≠ c → p' i = a*p i) :
    ∑ i, p' i * potential d W (v i) ≤ (1-a/(2*potentialScale d W))*potential d W c := by
  have hc' : 0 < c := by linarith
  have h₀ := scale_pos hd hw
  have hm' : c ≤ d*W^2 := by
    apply mode_bound (by positivity) hw hc'.le
    rw [← hm]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hv i)
  have h₁ : ∑ i, p i * potential d W (v i) ≤ potential d W c - 1 := by
    calc
      _ ≤ ∑ i, p i * (potentialScale d W + logPotential d W (v i)) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i)
        rw [potential]
        split
        · exact add_nonneg h₀.le (logPotential_nonneg hd hw (hv i))
        exact le_rfl
      _ ≤ _ := by
        simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hs,one_mul]
        rw [potential,ite_eq_right hc'.ne']
        linarith only [logPotential_decrease hd hw hc hp hv hs hm ht]
  have h₂ : ∑ i, p' i * (potential d W (v i)-potential d W c) =
      a*∑ i, p i * (potential d W (v i)-potential d W c) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : v i = c
    · simp [hi]
    rw [he i hi,mul_assoc]
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hs,hs',one_mul] at h₂
  have hu := potential_upper hd hw hc'.le hm'
  have h₃ : a/(2*potentialScale d W)*potential d W c ≤ a := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hu ha
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_left h₁ ha]

end Kpz.Profile.Casimir
