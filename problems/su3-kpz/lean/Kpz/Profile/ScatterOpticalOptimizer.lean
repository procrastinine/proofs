import Kpz.Profile.ScatterOpticalVariance

/-!
# Optimization of the rectangular row estimate

The cube of the gain has a rational upper bound in the square of
the rapidity ratio. It is attained at an explicit row scale. A second
polynomial identity locates the maximum over rapidity ratios. Finally,
the maximizing height can be chosen to be the integer part of d/2.
-/

noncomputable section
open Real

namespace Kpz.Profile.Optical

/-- The two parameters are rapidity divided by width, and width
multiplied by the cube root of the smoothing frequency. -/
def trialGain (c r A : ℝ) : ℝ :=
  c*(2*r*A/(r^2+1/4)-(r^2+1/4-c/2)*A^4)

def optimalSquare (c : ℝ) : ℝ :=
  let b := 1/4-c/2
  (1/4-2*b+√((1/4-2*b)^2+6*b))/6

def optimalRapidity (c : ℝ) : ℝ := √(optimalSquare c)

def optimalScale (c : ℝ) : ℝ :=
  let r := optimalRapidity c
  let V := r^2+1/4
  (r/(2*V*(V-c/2)))^(1/3:ℝ)

def optimalGain (c : ℝ) : ℝ :=
  trialGain c (optimalRapidity c) (optimalScale c)

private def envelope (c y : ℝ) := 27*c^3*y^2/(16*(y+1/4)^4*(y+1/4-c/2))

private lemma cubic_certificate (r A B V : ℝ) (hv : 0 < V) :
    27*r^4 - 16*V^4*B*(2*r*A/V-B*A^4)^3 =
      (r-2*B*V*A^3)^2 * (2*r^2+(5*r-2*B*V*A^3)^2) := by
  field_simp
  ring

private lemma envelope_difference (c r A : ℝ) (hc : c ≤ 1/3) :
    let V := r^2+1/4
    let B := V-c/2
    envelope c (r^2) - trialGain c r A ^ 3 =
      c^3*((r-2*B*V*A^3)^2*(2*r^2+(5*r-2*B*V*A^3)^2))/(16*V^4*B) := by
  intro V B
  have hv : 0 < V := by unfold V; positivity
  have hb : 0 < B := by unfold B V; linarith [sq_nonneg r]
  rw [←cubic_certificate _ _ _ _ hv]
  change 27*c^3*(r^2)^2/(16*V^4*B) - (c*(2*r*A/V-B*A^4))^3 = _
  field_simp

private lemma envelope_le_aux {x y b : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hb : 0 < b)
    (he : 3*x^2 + (2*b-1/4)*x-b/2 = 0) :
    y^2*(x+1/4)^4*(x+b) ≤ x^2*(y+1/4)^4*(y+b) := by
  have hp : 0 ≤ (y-x)^2 *
      (x^3*y^2*(y+2*x+1+b) + ((1/4)^4+4*(1/4)^3*b)*x*y + (1/4)^4*b*(x+2*y)) := by
    positivity
  apply le_of_mul_le_mul_left _ hx
  linear_combination hp - (y-x)*y^2*(x+1/4)^3*he

lemma optimalSquare_pos {c : ℝ} (hc : c ≤ 1/3) : 0 < optimalSquare c := by
  let b := 1/4-c/2
  have hb : 0 < b := by unfold b; linarith
  have hs : |1/4-2*b| < √((1/4-2*b)^2+6*b) := by
    apply (lt_sqrt (abs_nonneg _)).mpr
    rw [sq_abs]
    linarith
  have he := (neg_le_abs (1/4-2*b)).trans_lt hs
  change 0 < (1/4-2*b+√((1/4-2*b)^2+6*b))/6
  linarith

lemma optimalSquare_eq {c : ℝ} (hc : c ≤ 1/3) :
    let x := optimalSquare c
    let b := 1/4-c/2
    3*x^2 + (2*b-1/4)*x-b/2 = 0 := by
  intro x b
  have hb : 0 < b := by unfold b; linarith
  have hs := sq_sqrt (show 0 ≤ (1/4-2*b)^2+6*b by positivity)
  change 3*((1/4-2*b+√((1/4-2*b)^2+6*b))/6)^2 +
    (2*b-1/4)*((1/4-2*b+√((1/4-2*b)^2+6*b))/6)-b/2 = 0
  linear_combination hs/12

private lemma envelope_max {c y : ℝ} (hc₀ : 0 ≤ c) (hc : c ≤ 1/3) (hy : 0 ≤ y) :
    envelope c y ≤ envelope c (optimalSquare c) := by
  let b := 1/4-c/2
  let x := optimalSquare c
  have hx : 0 < x := optimalSquare_pos hc
  have hb : 0 < b := by unfold b; linarith
  have hp := envelope_le_aux hx hy hb (optimalSquare_eq hc)
  unfold envelope
  rw [add_sub_assoc,add_sub_assoc x,div_le_div_iff₀ (by positivity) (by positivity)]
  linear_combination (16*27*c^3)*hp

lemma optimalRapidity_pos {c : ℝ} (hc : c ≤ 1/3) : 0 < optimalRapidity c :=
  sqrt_pos.mpr (optimalSquare_pos hc)

lemma optimalScale_pos {c : ℝ} (hc : c ≤ 1/3) : 0 < optimalScale c := by
  let r := optimalRapidity c
  let V := r^2+1/4
  have hr : 0 < r := optimalRapidity_pos hc
  have hv : 0 < V := by unfold V; positivity
  have hb : 0 < V-c/2 := by unfold V; linarith [sq_nonneg r]
  exact Real.rpow_pos_of_pos (div_pos hr (mul_pos (by positivity) hb)) _

lemma optimalScale_cube {c : ℝ} (hc : c ≤ 1/3) :
    let r := optimalRapidity c
    let V := r^2+1/4
    optimalScale c ^ 3 = r/(2*V*(V-c/2)) := by
  intro r V
  have hr : 0 < r := optimalRapidity_pos hc
  have hv : 0 < V := by unfold V; positivity
  have hb : 0 < V-c/2 := by unfold V; linarith [sq_nonneg r]
  have hp : 0 ≤ r/(2*V*(V-c/2)) := by positivity
  change ( (r/(2*V*(V-c/2)))^(1/3:ℝ))^3 = _
  rw [←Real.rpow_mul_natCast hp]
  norm_num

lemma optimalGain_cube {c : ℝ} (hc : c ≤ 1/3) :
    let x := optimalSquare c
    optimalGain c ^ 3 = 27*c^3*x^2/(16*(x+1/4)^4*(x+1/4-c/2)) := by
  intro x
  let r := optimalRapidity c
  let V := r^2+1/4
  have hv : 0 < V := by unfold V; positivity
  have hb : 0 < V-c/2 := by unfold V; linarith [sq_nonneg r]
  have he : r-2*(V-c/2)*V*optimalScale c^3 = 0 := by
    rw [optimalScale_cube hc]
    change r-2*(V-c/2)*V*(r/(2*V*(V-c/2))) = 0
    rw [show 2*(V-c/2)*V = 2*V*(V-c/2) by ring,mul_div_cancel₀ _ (by positivity),sub_self]
  have h := envelope_difference c r (optimalScale c) hc
  dsimp only at h
  rw [he,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,mul_zero,zero_div] at h
  have hr : r^2 = x := sq_sqrt (optimalSquare_pos hc).le
  rw [hr] at h
  exact (sub_eq_zero.mp h).symm

theorem trialGain_le_optimal {c : ℝ} (hc₀ : 0 ≤ c) (hc : c ≤ 1/3) (r A : ℝ) :
    trialGain c r A ≤ optimalGain c := by
  have hp : 0 ≤ envelope c (r^2) - trialGain c r A ^ 3 := by
    have hb : 0 < r^2+1/4-c/2 := by linarith [sq_nonneg r]
    rw [envelope_difference c r A hc]
    positivity
  have h := (sub_nonneg.mp hp).trans (envelope_max hc₀ hc (sq_nonneg r))
  apply (show Odd (3:ℕ) by decide).strictMono_pow.le_iff_le.mp
  rw [optimalGain_cube hc]
  exact h

lemma optimalGain_nonneg {c : ℝ} (hc₀ : 0 ≤ c) (hc : c ≤ 1/3) : 0 ≤ optimalGain c := by
  simpa [trialGain]
    using trialGain_le_optimal hc₀ hc 0 0

lemma trialGain_mono {c c' r A : ℝ} (hc : 0 < c) (hcc : c ≤ c')
    (hg : 0 ≤ trialGain c r A) : trialGain c r A ≤ trialGain c' r A := by
  have hp : 0 ≤ 2*r*A/(r^2+1/4)-(r^2+1/4-c/2)*A^4 :=
    nonneg_of_mul_nonneg_right hg hc
  exact mul_le_mul hcc (sub_le_sub_left
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) _) hp (hc.le.trans hcc)

lemma optimalGain_mono {c c' : ℝ} (hc : 0 < c) (hcc : c ≤ c') (hc' : c' ≤ 1/3) :
    optimalGain c ≤ optimalGain c' :=
  (trialGain_mono hc hcc (optimalGain_nonneg hc.le (hcc.trans hc'))).trans
    (trialGain_le_optimal (hc.le.trans hcc) hc' _ _)

theorem optimalGain_uniform {c : ℝ} (hc : 1/4 ≤ c) (hc' : c ≤ 1/3) :
    4383/10000 ≤ optimalGain c := by
  refine le_trans ?_ (optimalGain_mono (by norm_num) hc hc')
  refine le_trans ?_ (trialGain_le_optimal (by norm_num) (by norm_num : (1:ℝ)/4 ≤ 1/3)
    (3/8) (6/5))
  norm_num [trialGain]

/-- A single height and an explicit choice of the two real parameters
attain the largest bound over all nontrivial rectangular rows. -/
theorem trialGain_max {d a : ℕ} (hd : 2 ≤ d) (ha₁ : 1 ≤ a) (ha : a < d) (r A : ℝ) :
    trialGain (varianceRatio d a) r A ≤ optimalGain (varianceRatio d (d/2)) :=
  (trialGain_le_optimal (varianceRatio_pos hd ha₁ ha).le (varianceRatio_upper hd a) r A).trans
    (optimalGain_mono (varianceRatio_pos hd ha₁ ha) (varianceRatio_max hd a)
      (varianceRatio_upper hd _))

end Kpz.Profile.Optical
