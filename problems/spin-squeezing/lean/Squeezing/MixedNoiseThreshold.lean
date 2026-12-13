module

public import Squeezing.MixedNoiseLimit

@[expose] public section

/-!
# The threshold for a vanishing squeezing cost

A Gaussian angle of variance $c_N N x^2$ allows a vanishing cost for
some choice of twisting angles if and only if $c_N\to0$. Whenever
this happens a cubic-time readout suffices. At the finer scale
$c_N\sim b/N^{2/3}$ the leading coefficient increases by $b/p^2$.
-/

noncomputable section
namespace Squeezing.MixedNoise

open Mixed Filter OAT CubicTime Exchange ChainOperators
open scoped Topology NNReal

variable {μ P C : ℕ → ℝ} {p a c b : ℝ}

/-- Variance of the common angle for nonnegative noise strength. -/
def variance (n : ℕ) (c x : ℝ) := (c * particles n * x^2).toNNReal

def sample (n : ℕ) (p x c : ℝ) :=
  common (variance n c x) (state (n+2) p x)

theorem variance_eq (n : ℕ) (hc : 0 ≤ c) (x : ℝ) :
    (variance n c x : ℝ) = c * particles n * x^2 := by
  have hn := size_pos n
  exact Real.coe_toNNReal _ (by positivity)

theorem sample_floor {n : ℕ} {x q : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hc : 0 ≤ c)
    (hw : Witness (sample n p x c) q) : c / ((1+c)*p^2) ≤ q :=
  all_time hp hp' hc (variance_eq n hc x).ge hw

theorem fixed_limit (h : Window μ a) (ha : 0 < a) (hP : Tendsto P atTop (𝓝 p))
    (hp : 0 < p) (hp' : ∀ n, 0 < P n ∧ P n ≤ 1)
    (hC : Tendsto C atTop (𝓝 c)) (hc : ∀ n, 0 ≤ C n) :
    Tendsto (fun n => cost (sample n (P n) (μ n) (C n))) atTop
      (𝓝 (c/((1+c)*p^2))) := by
  have h₀ := ge_of_tendsto' hC hc
  have he := optimum (z:=fun _ => 1) (w:=fun n => law (P n))
    h ha hP hp hC h₀ (fun n => variance_eq n (hc n) (μ n)) inverse_square
    (b:=c) (by simpa only [one_mul] using! hC)
    (Eventually.of_forall fun _ => zero_le_one)
    (Eventually.of_forall fun n => ⟨signs _ (hp' n).1.le (hp' n).2,
      pow_le_one₀ (hp' n).1.le (hp' n).2⟩)
  rw [show (0*coefficient p a+c/p^2)/(1+c) = c/((1+c)*p^2) by field_simp; ring] at he
  simpa only [sample,state,one_mul] using! he

theorem vanishing_strength (hb : Tendsto (fun n => particles n^(2/3:ℝ)*C n) atTop (𝓝 b)) :
    Tendsto C atTop (𝓝 0) := by
  have he := hb.mul inverse_square
  rw [mul_zero] at he
  apply he.congr'
  filter_upwards with n
  have hs := scale_positive n
  rw [←scale_square]
  field_simp

theorem crossover (h : Window μ a) (ha : 0 < a) (hP : Tendsto P atTop (𝓝 p))
    (hp : 0 < p) (hp' : ∀ n, 0 < P n ∧ P n ≤ 1)
    (hb : Tendsto (fun n => particles n^(2/3:ℝ)*C n) atTop (𝓝 b)) (hc : ∀ n, 0 ≤ C n) :
    Tendsto (fun n => particles n^(2/3:ℝ)*cost (sample n (P n) (μ n) (C n)))
      atTop (𝓝 (coefficient p a+b/p^2)) := by
  have ht (n : ℕ) := Real.rpow_pos_of_pos (size_pos n) (2/3:ℝ)
  have hl : Tendsto (fun n => particles n^(2/3:ℝ)/scale n^2) atTop (𝓝 1) := by
    apply (tendsto_const_nhds (x:=(1:ℝ))).congr'
    filter_upwards with n
    rw [scale_square,div_self (ht n).ne']
  have he := optimum (w:=fun n => law (P n))
    h ha hP hp (vanishing_strength hb) (le_refl _) (fun n => variance_eq n (hc n) (μ n))
    hl hb (Eventually.of_forall fun n => (ht n).le)
    (Eventually.of_forall fun n => ⟨signs _ (hp' n).1.le (hp' n).2,
      pow_le_one₀ (hp' n).1.le (hp' n).2⟩)
  simpa only [sample,state,one_mul,add_zero,div_one] using! he


theorem necessary (hp : 0 < p) (hp' : p ≤ 1) (hc : ∀ n, 0 ≤ C n)
    {q : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 0))
    (hw : ∀ᶠ n in atTop, Witness (sample n p (μ n) (C n)) (q n)) :
    Tendsto C atTop (𝓝 0) := by
  have hh := hq.mul_const (p^2)
  rw [zero_mul] at hh
  have ht := hh.const_mul 2
  rw [mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall hc
  filter_upwards [hw,hh.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2))]
    with n hn he
  have hu := hc n
  have hl := sample_floor hp hp' hu hn
  rw [div_le_iff₀ (by positivity)] at hl
  linear_combination 2*hl + (2*C n)*he.le

theorem sufficient (h : Window μ a) (ha : 0 < a) (hp : 0 < p) (hp' : p ≤ 1)
    (hc : ∀ n, 0 ≤ C n) (hC : Tendsto C atTop (𝓝 0)) :
    ∃ q : ℕ → ℝ, Tendsto q atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      p*particles n/4 ≤ mean (sample n p (μ n) (C n)) (jx (n+2)) ∧
      Witness (sample n p (μ n) (C n)) (q n) := by
  have hd := fun n => variance_eq n (hc n) (μ n)
  have ht := ratio_limit (z:=fun _ => 1) h ha tendsto_const_nhds hp hC (le_refl _) hd
    inverse_square (b:=0) (by simpa only [one_mul] using! hC) 1
  simp only [one_mul,zero_mul,zero_div,add_zero] at ht
  refine ⟨_,ht,?_⟩
  have hu := contrast_limit h (tendsto_const_nhds (x:=p)) (small_variance h hC hd)
  filter_upwards [hu.eventually (eventually_gt_nhds (half_lt_self hp))] with n hn
  have hw := signs (n+2) hp.le hp'
  refine ⟨?_,trial hw (pow_le_one₀ hp.le hp') ((half_pos hp).trans hn).ne'⟩
  rw [sample,state,mean_x hw]
  linarith only [mul_le_mul_of_nonneg_left hn.le (size_pos n).le]

theorem threshold (hp : 0 < p) (hp' : p ≤ 1) (hc : ∀ n, 0 ≤ C n) :
    (∃ μ q : ℕ → ℝ, Tendsto q atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, Witness (sample n p (μ n) (C n)) (q n)) ↔
      Tendsto C atTop (𝓝 0) := by
  constructor
  · rintro ⟨_,_,hq,hw⟩
    exact necessary hp hp' hc hq hw
  · intro hC
    obtain ⟨q,hq,hw⟩ := sufficient (fixed_window 1) zero_lt_one hp hp' hc hC
    exact ⟨twistAngle 1,q,hq,hw.mono fun _ hn => hn.2⟩

end Squeezing.MixedNoise
