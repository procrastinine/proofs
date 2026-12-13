module

public import Squeezing.MixedOptimalGaussian

@[expose] public section

/-!
# The sharp relative Gaussian cost

For each spin count, the noise parameter $c$ fixes the variance
$cNx^2$ of the common random angle at twisting angle $x$. The lower
bound is uniform in both $x$ and $c$. The matching cubic readout works
for every convergent sequence of noise parameters, even if the ratio
to the scale $N^{-2/3}$ oscillates.
-/

noncomputable section
namespace Squeezing.Mixed.Optimal

open MixedNoise ChainOperators OAT CubicTime Filter
open scoped Topology NNReal

variable {p c x q ε : ℝ} {n : ℕ} {C : ℕ → ℝ}

def gaussianCost (n : ℕ) (p c : ℝ) :=
  (minimum p / particles n^(2/3:ℝ) + c/p^2)/(1+c)

theorem gaussianCost_pos (n : ℕ) (hp : 0 < p) (hc : 0 ≤ c) :
    0 < gaussianCost n p c := by
  have hh := minimum_pos hp
  have hn := size_pos n
  unfold gaussianCost
  positivity

theorem finite_lower (hp : 0 < p) (hp' : p ≤ 1) (hc : 0 ≤ c)
    (hw : Witness (sample n p x c) q) :
    floor n p + (1/p^2-floor n p)*c ≤ q*(1+c)*(1+p^2*floor n p) := by
  have hf := floor_nonnegative hp n
  have hq := sample_floor hp hp' hc hw
  have hq' := (show 0 ≤ c/((1+c)*p^2) by positivity).trans hq
  rcases le_total c 1 with hs|hs
  · have h := sample_lower hp hp' hc hs hw
    have ht := term_nonnegative n hp hc hs
    rw [noisyFloor,div_le_iff₀ (by positivity),mixedTerm] at h
    have he : c/p^2*p^2 = c := div_mul_cancel₀ _ (by positivity)
    linear_combination h + q*he + 2*q*c*p^2*hf
  · rw [div_le_iff₀ (by positivity)] at hq
    have hu : c/p^2 ≤ q*(1+c) := by rw [div_le_iff₀ (by positivity)]; linarith
    linear_combination hu + floor n p*hs + q*(1+c)*p^2*hf

theorem vanishing_floor (hp : 0 < p) :
    Tendsto (fun n => floor n p) atTop (𝓝 0) := by
  have h := (floor_limit hp).mul inverse_square
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards with n
  have hs := scale_positive n
  field_simp

theorem uniform_lower (hp : 0 < p) (hp' : p ≤ 1) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ c x q : ℝ, 0 ≤ c → Witness (sample n p x c) q →
      (1-ε)*gaussianCost n p c ≤ q := by
  have hf := vanishing_floor hp
  have hD := (hf.const_mul (p^2)).const_add 1
  rw [mul_zero,add_zero] at hD
  have hA := (floor_limit hp).div hD one_ne_zero
  have hB := (hf.const_sub (1/p^2)).div hD one_ne_zero
  rw [div_one] at hA
  rw [sub_zero,div_one] at hB
  have ha : (1-ε)*minimum p < minimum p := by nlinarith [minimum_pos hp]
  have hb : (1-ε)*(1/p^2) < 1/p^2 := by nlinarith [show 0 < 1/p^2 by positivity]
  filter_upwards [hA.eventually (eventually_gt_nhds ha),
    hB.eventually (eventually_gt_nhds hb)] with n hA' hB' c x q hc hw
  have hs := scale_positive n
  have h0 := floor_nonnegative hp n
  have hu : (1-ε)*minimum p/scale n^2*(1+p^2*floor n p) ≤ floor n p := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (floor _ _)]
    exact ((lt_div_iff₀ (by positivity)).mp hA').le
  have hv : (1-ε)*(1/p^2)*(1+p^2*floor n p) ≤ 1/p^2-floor n p :=
    ((lt_div_iff₀ (by positivity)).mp hB').le
  rw [gaussianCost,←scale_square,←mul_div_assoc,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < 1+p^2*floor n p by positivity)
  linear_combination hu + c*hv + finite_lower hp hp' hc hw


theorem uniform_upper {μ : ℕ → ℝ} (h : Window μ (angle p))
    (hp : 0 < p) (hp' : p ≤ 1) (hC : Tendsto C atTop (𝓝 c)) (hc : ∀ n, 0 ≤ C n)
    (he : 0 < ε) :
    ∀ᶠ n in atTop,
      let ρ := sample n p (μ n) (C n)
      p*particles n/4 ≤ mean ρ (jx (n+2)) ∧
      Witness ρ ((1+ε)*gaussianCost n p (C n)) := by
  let D n := variance n (C n) (μ n)
  have hd : ∀ n, (D n:ℝ) = C n * particles n * μ n^2 := fun n => variance_eq n (hc n) _
  have h0 := ge_of_tendsto' hC hc
  have ha := angle_pos hp
  have hP := tendsto_const_nhds (x:=p) (f:=atTop (α:=ℕ))
  have hv := small_variance h hC hd
  have hm := MixedNoise.contrast_limit h hP hv
  have hS := hC.const_add 1
  have hA := (diagonal_limit h ha hP hC hd 1).mul (hm.pow 2)
  have hB := ((exp_limit hv).mul ((MixedNoise.determinant_limit h ha hP).sub_const 1)).const_add 1
  have hg := pair_limit h hv
  have hμ : Tendsto (fun n => scale n^2*μ n) atTop (𝓝 (angle p)) := h
  have hR := ((((fraction_limit 1).mul_const (p^2)).mul (hμ.pow 2)).mul (response_limit hv)).mul hg
  have h₁ := hS.mul hB
  have h₂ := hS.mul hR
  have h₃ := hA.const_mul ((1+ε)*minimum p)
  have h₄ := hA.const_mul ((1+ε)*(1/p^2))
  have e₁ : (1+c)*(1+1*(1+p^2*angle p^6/6-1)) <
      (1+ε)*minimum p*((1+c)*(p*angle p)^2*p^2) := by
    have hj : minimum p*((1+c)*(p*angle p)^2*p^2) =
        (1+c)*(1+1*(1+p^2*angle p^6/6-1)) := by
      rw [minimum,coefficient]
      field_simp
      ring
    rw [mul_assoc,hj]
    have ht : 0 < (1+c)*(1+1*(1+p^2*angle p^6/6-1)) := by ring_nf; positivity
    exact lt_mul_of_one_lt_left ht (by linarith)
  have e₂ : (1+c)*(1*p^2*angle p^2*1*1) <
      (1+ε)*(1/p^2)*((1+c)*(p*angle p)^2*p^2) := by
    field_simp
    nlinarith
  filter_upwards [hm.eventually (eventually_gt_nhds (half_lt_self hp)),
    h₁.eventually_lt h₃ e₁,h₂.eventually_lt h₄ e₂] with n hm' h₁' h₂'
  have hpol : 0 < MixedNoise.contrast n p (μ n) (D n) := (half_pos hp).trans hm'
  have hs := scale_positive n
  have ht := signs (n+2) hp.le hp'
  have hc' := hc n
  have hV : 0 ≤ MixedNoise.excess n p (μ n) (D n) := excess_nonneg n p _ (D n).2
  refine ⟨?_,(trial ht (pow_le_one₀ hp.le hp') hpol.ne').mono ?_⟩
  · rw [sample,state,MixedNoise.mean_x ht]
    linarith only [mul_le_mul_of_nonneg_left hm'.le (size_pos n).le]
  rw [MixedNoise.upper,gaussianCost,←scale_square,←mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity),expansion]
  have he' : ((n:ℝ)+1)*p^2*(D n:ℝ) = C n*scale n^2*
      (fraction 1 n*p^2*(scale n^2*μ n)^2) := by
    rw [fraction,hd,←scale_cube]
    field_simp
  rw [he']
  linear_combination (norm := (field_simp; ring_nf; exact le_rfl)) h₁'.le + C n*scale n^2*h₂'.le


theorem crossover_lower {b L : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (hb : Tendsto (fun n => particles n^(2/3:ℝ)*C n) atTop (𝓝 b)) (hc : ∀ n, 0 ≤ C n)
    (hL : L < minimum p + b/p^2) :
    ∀ᶠ n in atTop, ∀ x q : ℝ, Witness (sample n p x (C n)) q →
      L < particles n^(2/3:ℝ)*q := by
  have hC := vanishing_strength hb
  have ht := ((((hC.const_sub 1).mul (floor_limit hp)).add (hb.div_const (p^2)))).div
    ((hC.const_add 1).mul (((vanishing_floor hp).const_mul (p^2)).const_add 1)) (by norm_num)
  rw [sub_zero,one_mul,mul_zero,add_zero,one_mul,div_one] at ht
  filter_upwards [ht.eventually (eventually_gt_nhds hL)] with n hn x q hq
  apply lt_of_lt_of_le hn
  have hh := hc n
  have hf := floor_nonnegative hp n
  have hu := size_pos n
  rw [Pi.div_apply,div_le_iff₀ (by positivity),scale_square]
  linear_combination particles n^(2/3:ℝ)*finite_lower hp hp' hh hq

theorem crossover_upper {b : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (hb : Tendsto (fun n => particles n^(2/3:ℝ)*C n) atTop (𝓝 b)) (hc : ∀ n, 0 ≤ C n) :
    Tendsto (fun n => particles n^(2/3:ℝ)*cost (sample n p (twistAngle (angle p) n) (C n)))
      atTop (𝓝 (minimum p+b/p^2)) :=
  MixedNoise.crossover (fixed_window (angle p)) (angle_pos hp) tendsto_const_nhds hp
    (fun _ => ⟨hp,hp'⟩) hb hc

end Squeezing.Mixed.Optimal
