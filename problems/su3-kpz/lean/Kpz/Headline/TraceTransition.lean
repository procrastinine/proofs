module

public import Kpz.Headline.TraceJet
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A uniform derivative bound for the smooth cutoff

The first three derivatives of the function which glues the two
constant pieces are polynomials in the reciprocal variable times
a decaying exponential. A factorial estimate controls all of them,
including at the endpoints.
-/

@[expose] public section
noncomputable section

open Real Set Filter Polynomial
open scoped ContDiff Topology

namespace Kpz.Headline.Static.Comparison

private lemma monomial_bound (x : ℝ) (n : ℕ) :
    |(x⁻¹)^n*expNegInvGlue x| ≤ (n.factorial:ℝ) := by
  by_cases hx : x ≤ 0
  · rw [expNegInvGlue.zero_of_nonpos hx,mul_zero,abs_zero]
    positivity
  have hp : 0 < x := lt_of_not_ge hx
  rw [expNegInvGlue,ite_eq_right hx,Real.exp_neg,←div_eq_mul_inv,abs_of_nonneg (by positivity),
    div_le_iff₀ (by positivity),mul_comm]
  exact (div_le_iff₀ (by positivity : (0:ℝ) < n.factorial)).mp (pow_div_factorial_le_exp x⁻¹ (by positivity) n)

private lemma step {f g : ℝ → ℝ} {x A : ℝ} {n : ℕ} (hf : ContDiffAt ℝ ∞ f x)
    (hd : ∀ y, HasDerivAt f (g y) y) (ha : |f x| ≤ A) (hg : Jet n 1 g x A) :
    Jet (n+1) 1 f x A := by
  refine ⟨ha,hf,fun v hv => ?_⟩
  have he : directionD v f = fun y => v*g y := by
    funext y
    rw [directionD,fderiv_eq_smul_deriv,(hd y).deriv,smul_eq_mul]
  rw [he,mul_one]
  exact (hg.scale v).bound zero_le_one (mul_le_of_le_one_left hg.nonneg
    (by rwa [←Real.norm_eq_abs]))

private def term (p : ℝ[X]) (x : ℝ) := p.eval x⁻¹ * expNegInvGlue x

private lemma next {p q : ℝ[X]} {x A : ℝ} {n : ℕ}
    (he : X^2*(p-derivative p) = q) (ha : |term p x| ≤ A) (hg : Jet n 1 (term q) x A) :
    Jet (n+1) 1 (term p) x A := by
  refine step ((expNegInvGlue.contDiff_polynomial_eval_inv_mul p).contDiffAt) ?_ ha hg
  intro y
  rw [←he]
  exact expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul p y

private lemma second_glue (x : ℝ) : |term (X^4-2*X^3) x| ≤ 36 := by
  have h₃ := abs_le.mp (monomial_bound x 3)
  have h₄ := abs_le.mp (monomial_bound x 4)
  norm_num [Nat.factorial,-inv_pow] at h₃ h₄
  simp only [term,eval_sub,eval_mul,eval_pow,eval_X,eval_ofNat]
  rw [abs_le]
  constructor <;> linarith only [h₃,h₄]

lemma glue_derivatives (x : ℝ) : deriv expNegInvGlue x ∈ Icc (0:ℝ) 2 ∧
    |deriv (deriv expNegInvGlue) x| ≤ 36 := by
  have h1 (x : ℝ) : deriv expNegInvGlue x = term (X^2) x := by
    have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x
    simpa [term] using h.deriv
  have h2 : deriv (term (X^2)) x = term (X^4-2*X^3) x := by
    have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (X^2) x
    rw [show X^2*(X^2-derivative (X^2 : ℝ[X])) = X^4-2*X^3 by
      simp [derivative_pow]; norm_num [map_ofNat]; ring] at h
    exact h.deriv
  rw [funext h1,h2]
  refine ⟨⟨?_,?_⟩,second_glue x⟩
  · simp only [term,eval_pow,eval_X]
    exact mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _)
  · simpa [term,Nat.factorial] using le_trans (le_abs_self _) (monomial_bound x 2)

theorem glue_bound (x : ℝ) : Jet 3 1 expNegInvGlue x (10^4) := by
  have hz : term 1 = expNegInvGlue := by funext u; simp [term]
  rw [←hz]
  apply next (q := X^2) (by simp)
  · simpa [term] using (monomial_bound x 0).trans (by norm_num : (Nat.factorial 0:ℝ) ≤ 10^4)
  apply next (q := X^4-2*X^3) (by simp [derivative_pow]; norm_num [map_ofNat]; ring)
  · simpa [term] using (monomial_bound x 2).trans (by norm_num [Nat.factorial] : (Nat.factorial 2:ℝ) ≤ 10^4)
  apply next (q := X^6-6*X^5+6*X^4) (by simp [derivative_pow]; norm_num [map_ofNat]; ring)
  · exact (second_glue x).trans (by norm_num)
  have h₄ := abs_le.mp (monomial_bound x 4)
  have h₅ := abs_le.mp (monomial_bound x 5)
  have h₆ := abs_le.mp (monomial_bound x 6)
  norm_num [Nat.factorial,-inv_pow] at h₄ h₅ h₆
  simp only [Jet,term,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_ofNat]
  rw [abs_le]
  constructor <;> linarith only [h₄,h₅,h₆]

lemma glue_sum (x : ℝ) : 1/8 ≤ expNegInvGlue x + expNegInvGlue (1-x) := by
  have hp : 1/8 ≤ expNegInvGlue (1/2) := by
    rw [expNegInvGlue,ite_eq_right (by norm_num),Real.exp_neg]
    rw [show ((1:ℝ)/2)⁻¹ = 2 by norm_num, ←one_div]
    have hx : Real.exp 2 ≤ 8 := by
      rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
      nlinarith [Real.exp_one_lt_d9,Real.exp_pos 1]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  rcases le_total (1/2) x with h|h
  · exact (hp.trans (expNegInvGlue.monotone h)).trans
      (le_add_of_nonneg_right (expNegInvGlue.nonneg _))
  exact (hp.trans (expNegInvGlue.monotone (by linarith : 1/2 ≤ 1-x))).trans
    (le_add_of_nonneg_left (expNegInvGlue.nonneg _))

private lemma reflect {f : ℝ → ℝ} {x b A : ℝ} (h : Jet 3 1 f (b-x) A) :
    Jet 3 1 (fun y => f (b-y)) x A := by
  let L := -ContinuousLinearMap.id ℝ ℝ
  have hL : ∀ y, ‖L y‖ ≤ ‖y‖ := by intro y; simp [L]
  have hp : Jet 3 1 f (L x+b) A := by simpa [L,sub_eq_neg_add] using h
  simpa [L,sub_eq_neg_add] using Jet.affine L b hL hp

lemma transition_bound (x : ℝ) : Jet 3 1 Real.smoothTransition x (10^74) := by
  have h := glue_bound x
  have h' := h.add (reflect (glue_bound (1-x)))
  have ht := h'.inv (le_trans (by norm_num) (glue_sum x)) le_rfl (by norm_num)
  have hh := (h.mul (ht.bound zero_le_one Jet.reciprocal_three)).bound
    zero_le_one (by norm_num : (2:ℝ)^3*10^4*10^68 ≤ 10^74)
  unfold Real.smoothTransition
  simpa only [div_eq_mul_inv] using hh

lemma cutoff_bound (x : ℝ) : Jet 3 1 (fun y => Real.smoothTransition (2-y)) x (10^74) :=
  reflect (transition_bound (2-x))


private lemma transition_arithmetic {t D t₁ t₂ b b' c c' : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hD : 1/8 ≤ D)
    (hb : b ∈ Icc (0:ℝ) 2) (hb' : b' ∈ Icc (0:ℝ) 2)
    (hc : |c| ≤ 36) (hc' : |c'| ≤ 36)
    (h₁ : t₁*D+t*(b-b') = b)
    (h₂ : t₂*D+t₁*(b-b')+(t₁*(b-b')+t*(c+c')) = c) :
    |t₁| ≤ 16 ∧ |t₂| ≤ 800 := by
  have hu := sub_nonneg.mpr ht.2
  have hs : 0 ≤ t₁*D := by
    linarith only [h₁,mul_nonneg hu hb.1,mul_nonneg ht.1 hb'.1]
  have hd : 0 < D := by linarith
  have ht₁ : 0 ≤ t₁ := nonneg_of_mul_nonneg_left hs hd
  have hh : |t₁| ≤ 16 := by
    rw [abs_of_nonneg ht₁]
    linarith only [h₁,mul_le_mul_of_nonneg_left hb.2 hu,mul_le_mul_of_nonneg_left hb'.2 ht.1,
      mul_le_mul_of_nonneg_left hD ht₁]
  have h₀ : |b-b'| ≤ 2 := abs_le.mpr ⟨by linarith [hb.1,hb'.2],by linarith [hb.2,hb'.1]⟩
  have h₃ : |t₁*(b-b')| ≤ 16*2 := by
    rw [abs_mul]
    exact mul_le_mul hh h₀ (abs_nonneg _) (by norm_num)
  have h₄ : |t₂*D| ≤ 100 := by
    rw [abs_le]
    constructor <;> linarith only [h₂,abs_le.mp h₃,
      mul_le_mul_of_nonneg_left (abs_le.mp hc).1 hu,
      mul_le_mul_of_nonneg_left (abs_le.mp hc).2 hu,
      mul_le_mul_of_nonneg_left (abs_le.mp hc').1 ht.1,
      mul_le_mul_of_nonneg_left (abs_le.mp hc').2 ht.1]
  rw [abs_mul,abs_of_pos hd] at h₄
  exact ⟨hh,by linarith only [h₄,mul_le_mul_of_nonneg_left hD (abs_nonneg t₂)]⟩

lemma transition_derivatives (x : ℝ) :
    |deriv Real.smoothTransition x| ≤ 16 ∧
    |deriv (deriv Real.smoothTransition) x| ≤ 800 := by
  let g := expNegInvGlue
  let t := Real.smoothTransition
  let D (y : ℝ) := g y + g (1-y)
  let D₁ (y : ℝ) := deriv g y - deriv g (1-y)
  have ht (y : ℝ) : HasDerivAt t (deriv t y) y :=
    ((Real.smoothTransition.contDiff (n:=1)).differentiable (by simp) y).hasDerivAt
  have ht₁ (y : ℝ) : HasDerivAt (deriv t) (deriv (deriv t) y) y :=
    (Real.smoothTransition.contDiff.differentiable_deriv_two y).hasDerivAt
  have hg (y : ℝ) : HasDerivAt g (deriv g y) y :=
    ((expNegInvGlue.contDiff (n:=1)).differentiable (by simp) y).hasDerivAt
  have hg₁ (y : ℝ) : HasDerivAt (deriv g) (deriv (deriv g) y) y :=
    (expNegInvGlue.contDiff.differentiable_deriv_two y).hasDerivAt
  have hD (y : ℝ) : HasDerivAt D (D₁ y) y := by
    have h := (hg y).add ((hg (1-y)).comp y ((hasDerivAt_id' y).const_sub 1))
    exact h.congr_deriv (by simp [D₁,sub_eq_add_neg])
  have hD₁ (y : ℝ) : HasDerivAt D₁ (deriv (deriv g) y + deriv (deriv g) (1-y)) y := by
    have h := (hg₁ y).sub ((hg₁ (1-y)).comp y ((hasDerivAt_id' y).const_sub 1))
    exact h.congr_deriv (by simp)
  have h₀ : t * D = g := by
    funext y
    exact div_mul_cancel₀ (g y) (show D y ≠ 0 from
      (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/8) (glue_sum y)).ne')
  have h₁ : deriv t * D + t * D₁ = deriv g := by
    funext y
    have h := (ht y).mul (hD y)
    rw [h₀] at h
    exact h.unique (hg y)
  have h₂ := ((ht₁ x).mul (hD x)).add ((ht x).mul (hD₁ x))
  rw [h₁] at h₂
  exact transition_arithmetic ⟨Real.smoothTransition.nonneg x,Real.smoothTransition.le_one x⟩
    (glue_sum x) (glue_derivatives x).1 (glue_derivatives (1-x)).1
    (glue_derivatives x).2 (glue_derivatives (1-x)).2
    (congrFun h₁ x) (h₂.unique (hg₁ x))

end Kpz.Headline.Static.Comparison
