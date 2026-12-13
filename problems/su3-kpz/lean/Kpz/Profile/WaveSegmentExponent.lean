import Kpz.Profile.WaveUniformSiteError
import Kpz.Profile.WaveUniformGridMean
import Kpz.Profile.WaveSquareDiskDirection

/-!
# Exponential moments of a single logarithmic increment
-/

noncomputable section

open Matrix Real MeasureTheory Filter Kpz.Profile.Scatter
open scoped Topology Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne


namespace Rail

variable {n : ℕ} [NeZero n] {U : SquareMatrix n} {x p : ℝ}

/-- The error terms vanish as the width r goes to zero, with a equal to the
real part of the spectral direction. -/
def exponent (j : Fin n) (p a r : ℝ) : ℝ :=
  p * (rankSlope j * a^2 + 4*((n:ℝ)+1)*|r| *|a|^3) +
    p^2 * (32*((n:ℝ)+1)*r^2*a^4 + 2*a^2/n)

lemma exp_fresh (hn : 1 < n) (j : Fin n) (hu : Uᴴ*U=1)
    (hx : |p| *(4*x^2+|x|) ≤ 1) :
    Integrable (fun L => exp (p*freshLog x U j L)) (lineLaw n) ∧
    (∫ L, exp (p*freshLog x U j L) ∂lineLaw n) ≤ exp (p^2*siteVariance x j) := by
  let f := freshLog x U j
  have hf : MemLp f 2 (lineLaw n) := freshLog_mem hu _ _
  have hi := hf.integrable (by norm_num)
  have hm : Integrable (fun L => 1+p*f L+p^2*f L^2) (lineLaw n) :=
    ((integrable_const _).add (hi.const_mul _)).add (hf.integrable_sq.const_mul _)
  have he : ∀ᵐ L ∂lineLaw n, ‖exp (p * f L)‖ ≤ 1+p*f L+p^2*f L^2 := by
    filter_upwards [lineLaw_line] with L hL
    have h : |p*f L| ≤ 1 := by
      rw [abs_mul]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg p)) hx
      have hv := (abs_sub (increment x U j L) (siteMean x j)).trans
        (add_le_add (increment_bound hu hL x j) (siteMean_linear hn j x))
      change |increment x U j L - siteMean x j| ≤ _
      exact hv.trans (le_of_eq (by ring))
    rw [Real.norm_of_nonneg (exp_pos _).le]
    have h' := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le h)
    rw [mul_pow] at h'
    linarith
  have hb := hm.mono' (hi.aestronglyMeasurable.aemeasurable.const_mul p).exp.aestronglyMeasurable he
  refine ⟨hb,(integral_mono_ae hb hm (he.mono fun _ h => (le_abs_self _).trans h)).trans ?_⟩
  have h₁ : Integrable (fun L => 1+p*f L) (lineLaw n) := (integrable_const _).add (hi.const_mul _)
  rw [integral_add h₁ (hf.integrable_sq.const_mul _),
    integral_add (integrable_const (1:ℝ)) (hi.const_mul p),integral_const,probReal_univ,
    one_smul,integral_const_mul,integral_const_mul]
  dsimp only [f]
  rw [freshLog_mean hu, freshLog_variance hu, mul_zero,add_zero,add_comm]
  exact add_one_le_exp _

theorem exp_step (hn : 1 < n) (j : Fin n) (hu : Uᴴ*U=1)
    {a r : ℝ} (hp : 0 ≤ p) (hx : |p| *(4*(r*a)^2+|r*a|) ≤ 1) :
    Integrable (fun L => exp (p*increment (r*a) U j L)) (lineLaw n) ∧
    (∫ L, exp (p*increment (r*a) U j L) ∂lineLaw n) ≤ exp (exponent j p a r * (r^2/((n:ℝ)+1))) := by
  obtain ⟨hf,he⟩ := exp_fresh hn j hu hx
  have eq (L : Line n) : exp (p*increment (r*a) U j L) =
      exp (p*siteMean (r*a) j) * exp (p*freshLog (r*a) U j L) := by
    rw [← exp_add]
    congr 1
    rw [freshLog]
    ring
  simp_rw [eq]
  refine ⟨hf.const_mul _,?_⟩
  rw [integral_const_mul]
  apply le_trans (mul_le_mul_of_nonneg_left he (exp_pos _).le)
  rw [← exp_add,exp_le_exp]
  have hmean := (le_abs_self _).trans (siteMean_quadratic hn j (r*a))
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left
    (sub_le_iff_le_add'.mp hmean) hp) (mul_le_mul_of_nonneg_left
    (siteVariance_le hn j (r*a)) (sq_nonneg p))) ?_
  apply le_of_eq
  rw [rankDrift,clock,exponent,rankSlope,abs_mul]
  rw [mul_pow |r| |a|, show |r|^3 = |r| * r^2 by rw [pow_succ,sq_abs,mul_comm]]
  field_simp

end Rail

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
