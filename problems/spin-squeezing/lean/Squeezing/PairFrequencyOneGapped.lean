module

public import Squeezing.PairFrequencyOneTaylor

@[expose] public section

/-!
# Finite-field shifts for arbitrary gapped pairs

The derivative estimate at large argument cancels the two powers
of time in the prefactor and the two in the squared-field change.
As a result the total correction for a uniformly gapped subarray
is bounded by a constant times the squared charge density for all
times, irrespective of the signs of the gaps or couplings.
-/

noncomputable section
namespace Squeezing.PairNoise.Frequency.One

variable {ι : Type*} [Fintype ι] {N j₀ G : ℝ} {J g : ι → ℝ}

def localShift (J g t x : ℝ) := g^2*t^2*J*F (t^2*(J^2+4*g^2*x^2))

def fieldShift (N : ℝ) (J g : ι → ℝ) (t x : ℝ) :=
  (∑ i, localShift (J i) (g i) t x)/N

theorem local_zero (J g t : ℝ) :
    localShift J g t 0 = g^2/J * (1-Real.sinc (J*t)) := by
  by_cases hj : J = 0
  · simp [localShift,hj]
  by_cases ht : t = 0
  · simp [localShift,ht]
  have he : Real.sinc |J*t| = Real.sinc (J*t) := by
    rcases le_total 0 (J*t) with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,Real.sinc_neg]
  rw [localShift,show t^2*(J^2+4*g^2*(0:ℝ)^2) = (J*t)^2 by ring,
    F,ite_eq_right (pow_ne_zero _ (mul_ne_zero hj ht)),Real.sqrt_sq_eq_abs,he]
  field_simp

theorem field_zero (N : ℝ) (J g : ι → ℝ) (t : ℝ) :
    fieldShift N J g t 0 = shift N J g t := by simp only [fieldShift,shift,local_zero]

theorem field_grid (N : ℝ) (d : ℕ) (γ W g t x : ℝ) :
    fieldShift N (freq d γ W) (fun _ => g) t x = U N d γ W g t (4*g^2*t^2*x^2) := by
  rw [fieldShift,U,field,Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [localShift,show t^2*((freq d γ W i)^2+4*g^2*x^2) =
    (freq d γ W i*t)^2+4*g^2*t^2*x^2 by ring]
  ring

private theorem F_delta {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h) :
    |F (x+h)-F x| ≤ 3/x^2*h := by
  have hb (z : ℝ) (hz : z ∈ Set.Ici x) : ‖F₁ z‖ ≤ 3/x^2 := by
    rw [Real.norm_eq_abs]
    exact (F₁_tail (hx.trans_le hz)).trans (div_le_div_of_nonneg_left
      (by norm_num) (by positivity) (pow_le_pow_left₀ hx.le hz 2))
  have ht := (convex_Ici x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.Ici x) (f := F) (f' := F₁)
    (fun z hz => (F_deriv (hx.trans_le hz)).hasDerivWithinAt)
    hb (show x ∈ Set.Ici x from le_rfl) (show x+h ∈ Set.Ici x from le_add_of_nonneg_right hh)
  simpa only [Real.norm_eq_abs,add_sub_cancel_left,abs_of_nonneg hh] using ht

theorem local_delta {J : ℝ} (hJ : J ≠ 0) (g t x : ℝ) :
    |localShift J g t x - localShift J g t 0| ≤ 12*g^4/|J|^3*x^2 := by
  by_cases ht : t = 0
  · simp only [ht,localShift,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      mul_zero,zero_mul,sub_self,abs_zero]
    positivity
  rw [localShift,localShift,←mul_sub,abs_mul,
    show t^2*(J^2+4*g^2*x^2) = t^2*J^2 + 4*t^2*g^2*x^2 by ring,
    show t^2*(J^2+4*g^2*(0:ℝ)^2) = t^2*J^2 by ring]
  apply (mul_le_mul_of_nonneg_left (F_delta (by positivity) (by positivity))
    (abs_nonneg (g^2*t^2*J))).trans
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ g^2*t^2),←sq_abs J]
  exact le_of_eq (by field_simp; ring)

theorem gapped_delta (h : Gapped N j₀ G J g) (t x : ℝ) :
    |fieldShift N J g t x - shift N J g t| ≤ 12*G^4/j₀^3*x^2 := by
  have hp := h.threshold
  rw [←field_zero,fieldShift,fieldShift,←sub_div,←Finset.sum_sub_distrib]
  apply h.average_bound (by positivity)
  intro i
  apply (local_delta (h.freq_ne i) _ _ _).trans
  have hg : (g i)^4 ≤ G^4 := by
    simpa only [show (4:ℕ)=2*2 by decide,pow_mul] using
      pow_le_pow_left₀ (sq_nonneg _) (h.coupling_sq i) 2
  exact mul_le_mul_of_nonneg_right
    (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hg (by norm_num))
      (by positivity) (pow_le_pow_left₀ hp.le (h.away i) 3)) (sq_nonneg x)

end Squeezing.PairNoise.Frequency.One
