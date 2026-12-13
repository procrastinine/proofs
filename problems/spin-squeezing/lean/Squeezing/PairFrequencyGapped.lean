module

public import Squeezing.PairFrequencyBounds

@[expose] public section

/-!
# Additional pairs bounded away from zero frequency

These pairs can change the deterministic slope. Their contribution
to the residual variance and to the error in the accumulated angle
is uniformly bounded, independently of the number of pairs.
-/

noncomputable section
namespace Squeezing.PairNoise.Frequency

open Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] {N j₀ G : ℝ} {J g : ι → ℝ}

def extraD (N : ℝ) (J g : ι → ℝ) (t : ℝ) :=
  (∑ i, g i^2*noise (J i) t)/N

def extraR2 (N : ℝ) (J : ι → ℝ) (t : ℝ) :=
  (∑ i, span (J i) t^2)/N

def bias (N : ℝ) (J g : ι → ℝ) :=
  (∑ i, g i^2/J i)/N

def shift (N : ℝ) (J g : ι → ℝ) (t : ℝ) :=
  (∑ i, g i^2/J i * (1-Real.sinc (J i*t)))/N

def accumulated (N : ℝ) (J g : ι → ℝ) (a t : ℝ) := t/2*(a-shift N J g t)

structure Gapped (N j₀ G : ℝ) (J g : ι → ℝ) : Prop where
  volume : 0 < N
  threshold : 0 < j₀
  count : (Fintype.card ι:ℝ) ≤ N
  away : ∀ i, j₀ ≤ |J i|
  coupling : ∀ i, |g i| ≤ G

namespace Gapped

variable (h : Gapped N j₀ G J g)
include h

theorem freq_ne (i : ι) : J i ≠ 0 :=
  abs_pos.mp (h.threshold.trans_le (h.away i))

theorem coupling_sq (i : ι) : g i^2 ≤ G^2 := by
  rw [←sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h.coupling i) 2

theorem denominator (i : ι) : j₀^2 ≤ J i^2 := by
  rw [←sq_abs (J i)]
  exact pow_le_pow_left₀ h.threshold.le (h.away i) 2

theorem average_bound {f : ι → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ i, |f i| ≤ K) : |(∑ i, f i)/N| ≤ K := by
  rw [abs_div,abs_of_pos h.volume,div_le_iff₀ h.volume]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun i _ => hf i)).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm K]
  exact mul_le_mul_of_nonneg_right h.count hK

theorem D_bound (t : ℝ) : |extraD N J g t| ≤ 2*G^2/j₀^2 := by
  have hp := h.threshold
  apply h.average_bound (by positivity)
  intro i
  rw [noise,ite_eq_right (h.freq_ne i),←mul_div_assoc,abs_div,abs_mul,
    abs_of_nonneg (sq_nonneg (g i)),abs_of_nonneg (sq_nonneg (J i)),
    abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _)),mul_comm (g i^2)]
  exact div_le_div₀ (by positivity) (mul_le_mul (by linarith [Real.neg_one_le_cos (J i*t)])
    (h.coupling_sq i) (sq_nonneg _) (by positivity)) (by positivity) (h.denominator i)

theorem R2_bound {t : ℝ} (ht : 0 ≤ t) : |extraR2 N J t| ≤ 1/j₀^2 := by
  have hp := h.threshold
  apply h.average_bound (by positivity)
  intro i
  rw [abs_of_nonneg (sq_nonneg _),span,ite_eq_right (h.freq_ne i)]
  apply (pow_le_pow_left₀ (le_min ht (by positivity)) (min_le_right _ _) 2).trans
  rw [div_pow,one_pow,sq_abs]
  exact one_div_le_one_div_of_le (by positivity) (h.denominator i)

theorem shift_bound (t : ℝ) : |t*(bias N J g - shift N J g t)| ≤ G^2/j₀^2 := by
  have hp := h.threshold
  rw [bias,shift,←sub_div,←Finset.sum_sub_distrib,←mul_div_assoc,Finset.mul_sum]
  apply h.average_bound (by positivity)
  intro i
  by_cases ht : t = 0
  · rw [ht,zero_mul,abs_zero]
    positivity
  have hi := h.freq_ne i
  rw [Real.sinc_of_ne_zero (mul_ne_zero hi ht),
    show t*(g i^2/J i - g i^2/J i*(1-Real.sin (J i*t)/(J i*t))) =
      g i^2*Real.sin (J i*t)/J i^2 by field_simp; ring,
    abs_div,abs_mul,abs_of_nonneg (sq_nonneg (g i)),abs_of_nonneg (sq_nonneg (J i))]
  exact div_le_div₀ (sq_nonneg _)
    ((mul_le_of_le_one_right (sq_nonneg _) (Real.abs_sin_le_one _)).trans (h.coupling_sq i))
    (by positivity) (h.denominator i)

theorem accumulated_error (a c t : ℝ) :
    |accumulated N J g a t - c*t/2| ≤
      (|t| * |a-bias N J g-c| + G^2/j₀^2)/2 := by
  rw [accumulated,show t/2*(a-shift N J g t) - c*t/2 =
    (t*(a-bias N J g-c)+t*(bias N J g-shift N J g t))/2 by ring,abs_div,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact add_le_add_right (h.shift_bound _) _

end Gapped

variable {Ns ts : ℕ → ℝ} {d : ℕ → ℕ} {γ W r b C : ℝ}

theorem bounded_correction {x y : ℕ → ℝ} {K L : ℝ} (hu : γ < 2)
    (ht : Tendsto ts atTop atTop) (hx : Tendsto (fun k => x k/(ts k)^(2-γ)) atTop (𝓝 L))
    (hy : ∀ᶠ k in atTop, |y k| ≤ K) :
    Tendsto (fun k => (x k + y k)/(ts k)^(2-γ)) atTop (𝓝 L) := by
  have hp := (tendsto_rpow_atTop (sub_pos.mpr hu)).comp ht
  have h₀ : Tendsto (fun k => y k/(ts k)^(2-γ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _
      ((tendsto_const_nhds (x:=K)).div_atTop hp)
    filter_upwards [hy,ht.eventually (eventually_gt_atTop 0)] with k hk hv
    rw [Function.comp_apply,abs_div,abs_of_pos (by positivity : 0 < (ts k)^(2-γ))]
    exact div_le_div_of_nonneg_right hk (by positivity)
  simp_rw [add_div]
  simpa using hx.add h₀

theorem full_law {ι : ℕ → Type*} [∀ k, Fintype (ι k)]
    {J g : (k : ℕ) → ι k → ℝ} (hγ : 0 < γ) (hu : γ < 2) (hW : 0 < W) (hr : 0 < r)
    (b : ℝ) (hN : Tendsto Ns atTop atTop) (ht : Tendsto ts atTop atTop)
    (hd : Tendsto (fun k => 2*(d k:ℝ)/Ns k) atTop (𝓝 r))
    (hC : ∀ᶠ k in atTop, ts k ≤ C * Real.sqrt (Ns k))
    (hg : ∀ᶠ k in atTop, Gapped (Ns k) j₀ G (J k) (g k)) :
    Tendsto (fun k => (D (Ns k) (d k) γ W b (ts k) + extraD (Ns k) (J k) (g k) (ts k)) /
      (ts k)^(2-γ)) atTop (𝓝 (coefficient γ W r b)) ∧
    Tendsto (fun k => (R2 (Ns k) (d k) γ W (ts k) + extraR2 (Ns k) (J k) (ts k)) /
      (ts k)^(2-γ)) atTop (𝓝 (duration γ W r)) := by
  obtain ⟨h₁,h₂⟩ := law hγ hu hW hr b hN ht hd hC
  refine ⟨bounded_correction hu ht h₁ (hg.mono fun _ hk => hk.D_bound _),?_⟩
  exact bounded_correction hu ht h₂ ((hg.and (ht.eventually (eventually_ge_atTop 0))).mono
    fun _ hk => hk.1.R2_bound hk.2)

end Squeezing.PairNoise.Frequency
