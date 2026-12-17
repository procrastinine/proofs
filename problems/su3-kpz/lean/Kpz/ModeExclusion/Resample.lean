import Kpz.ModeExclusion.Chaos

/-!
# Resampling a single block

A resampled final increment with the same marginal but independent
of the initial increment has zero fourth cumulant of the difference.
When it agrees with the original increment outside a small event, the
calculation below controls the error using only Gaussian marginals.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion

open scoped ENNReal NNReal RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ}
variable {r : ℝ≥0}

lemma raw_perturbation {E : Set Ω} (hE : MeasurableSet E)
    (he : ∀ᵐ ω ∂μ, ω ∉ E → X ω = Y ω) {n : ℕ}
    (hx : Integrable (fun ω => X ω ^ n) μ)
    (hy : Integrable (fun ω => Y ω ^ n) μ)
    (hx' : Integrable (fun ω => X ω ^ (2*n)) μ)
    (hy' : Integrable (fun ω => Y ω ^ (2*n)) μ) (t : ℝ) :
    t^2 * |raw μ X n - raw μ Y n| ≤ raw μ X (2*n) + raw μ Y (2*n) + t^4 * μ.real E := by
  have h (ω : Ω) (a : ω ∉ E → X ω = Y ω) :
      t^2 * |X ω ^ n - Y ω ^ n| ≤ X ω^(2*n) + Y ω^(2*n) +
        E.indicator (fun _ => t^4) ω := by
    rw [Nat.mul_comm 2 n,pow_mul,pow_mul]
    by_cases b : ω ∈ E
    · rw [Set.indicator_of_mem b]
      have hi := mul_le_mul_of_nonneg_left (abs_sub (X ω ^ n) (Y ω ^ n)) (sq_nonneg t)
      refine hi.trans ?_
      nlinarith [sq_nonneg (t^2 - |X ω ^ n|),sq_nonneg (t^2 - |Y ω ^ n|),
        sq_abs (X ω ^ n),sq_abs (Y ω ^ n)]
    · rw [Set.indicator_of_notMem b,a b,sub_self,abs_zero,mul_zero]
      positivity
  have h' := integral_mono_ae (((hx.sub' hy).abs).const_mul (t^2))
    ((hx'.fun_add hy').fun_add ((integrable_const _).indicator hE))
    (he.mono h)
  rw [integral_const_mul,integral_add (hx'.fun_add hy') ((integrable_const _).indicator hE),
    integral_add hx' hy',integral_indicator_const _ hE,smul_eq_mul,mul_comm (μ.real E)] at h'
  unfold raw
  rw [← integral_sub hx hy]
  exact (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (sq_nonneg t)).trans h'

namespace Normal

variable (h : HasLaw X (gaussianReal 0 r) μ) (k : HasLaw Y (gaussianReal 0 r) μ)
include h k

omit [IsProbabilityMeasure μ] in
lemma difference_moment {n : ℕ} (hn : n ≠ 0) (he : Even n) :
    raw μ (X-Y) n ≤ 2^(n-1)*(raw μ X n + raw μ Y n) := by
  have hx := pow_integrable (n:=n) (finite h (by simp)) hn
  have hy := pow_integrable (n:=n) (finite k (by simp)) hn
  have hz := pow_integrable (n:=n)
    ((finite h (by simp)).sub (finite k (by simp))) hn
  unfold raw
  rw [← integral_add hx hy,← integral_const_mul]
  apply integral_mono hz ((hx.fun_add hy).const_mul _)
  intro ω
  dsimp only
  rw [Pi.sub_apply,sub_eq_add_neg,← he.neg_pow (Y ω)]
  exact he.add_pow_le

lemma variance_bound : raw μ (X-Y) 2 ≤ 4*(r:ℝ) := by
  have he := difference_moment h k (n:=2) (by decide) (by decide)
  rw [second h,second k] at he
  norm_num at he
  linarith

lemma fourth_bound : raw μ (X-Y) 4 ≤ 48*(r:ℝ)^2 := by
  have he := difference_moment h k (n:=4) (by decide) (by decide)
  rw [fourth h,fourth k] at he
  norm_num at he
  linarith

lemma eighth_bound : raw μ (X-Y) 8 ≤ 26880*(r:ℝ)^4 := by
  have he := difference_moment h k (n:=8) (by decide) (by decide)
  rw [eighth h,eighth k] at he
  norm_num at he
  linarith

lemma centered_difference : Centered μ (X-Y) := by
  simpa only [neg_one_smul,← sub_eq_add_neg] using
    (centered h).add ((centered k).scale (-1))

lemma independent_difference (hi : IndepFun X Y μ) :
    cumulant μ (X-Y) = 0 := by
  have e : IndepFun X ((-1:ℝ) • Y) μ :=
    hi.comp (φ:=id) measurable_id (ψ:=fun x : ℝ => (-1:ℝ) * x) (by fun_prop)
  have hu := (centered h).cumulant_add ((centered k).scale (-1)) e
  rw [cumulant_scale,cumulant_zero h,cumulant_zero k,neg_one_smul,← sub_eq_add_neg] at hu
  simpa using hu

theorem resample {X' : Ω → ℝ} (h' : HasLaw X' (gaussianReal 0 r) μ)
    (hi : IndepFun X' Y μ) {E : Set Ω} (hE : MeasurableSet E)
    (he : ∀ᵐ ω ∂μ, ω ∉ E → X ω = X' ω) (t : ℝ) :
    t^2 * |cumulant μ (X-Y)| ≤
      53760*(r:ℝ)^4 + t^4 * μ.real E + 24*(r:ℝ)*(96*(r:ℝ)^2 + t^4 * μ.real E) := by
  have hg : ∀ᵐ ω ∂μ, ω ∉ E → (X-Y) ω = (X'-Y) ω :=
    he.mono fun ω hω hh => by simp [hω hh]
  have A := (centered_difference h k).fourth
  have B := (centered_difference h' k).fourth
  have e₂ := raw_perturbation hE hg (n:=2) (raw2_integrable A) (raw2_integrable B)
    (raw4_integrable A) (raw4_integrable B) t
  have e₄ := raw_perturbation hE hg (n:=4) (raw4_integrable A) (raw4_integrable B)
    (pow_integrable ((finite h (by norm_num)).sub (finite k (by norm_num))) (by decide))
    (pow_integrable ((finite h' (by norm_num)).sub (finite k (by norm_num))) (by decide)) t
  norm_num at e₂ e₄
  let a := raw μ (X-Y) 2
  let b := raw μ (X'-Y) 2
  have he' : t^2 * |a-b| ≤ 96*(r:ℝ)^2 + t^4 * μ.real E :=
    e₂.trans (by linarith [fourth_bound h k,fourth_bound h' k])
  have hx := raw_nonnegative (X:=X-Y) (μ:=μ) (by decide : Even 2)
  have hy := raw_nonnegative (X:=X'-Y) (μ:=μ) (by decide : Even 2)
  have hs : |a+b| ≤ 8*(r:ℝ) := by
    rw [abs_of_nonneg (add_nonneg hx hy)]
    linarith [variance_bound h k,variance_bound h' k]
  have hu : t^2 * |raw μ (X-Y) 4 - raw μ (X'-Y) 4| ≤
      53760*(r:ℝ)^4 + t^4 * μ.real E :=
    e₄.trans (by linarith [eighth_bound h k,eighth_bound h' k])
  have eq : cumulant μ (X-Y) =
      (raw μ (X-Y) 4 - raw μ (X'-Y) 4) - 3 * ((a-b)*(a+b)) := by
    have := independent_difference h' k hi
    unfold cumulant at this ⊢
    dsimp [a,b]
    linarith
  rw [eq]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (sq_nonneg t)).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
  have hb := mul_le_mul he' hs (abs_nonneg _) (by have := measureReal_nonneg (μ:=μ) (s:=E); positivity)
  linarith

end Normal
end Kpz.ModeExclusion
