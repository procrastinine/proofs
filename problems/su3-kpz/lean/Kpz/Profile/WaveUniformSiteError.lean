import Kpz.Profile.WaveUniformDriftMean

/-!
# Freezing a one-dimensional logarithmic increment

The variance at one site is independent of the current frame. To
replace the moving direction by a fixed one, a separate estimate
uses the overlap of the two line projections. Both residuals are
centred exactly.
-/

noncomputable section

open Matrix Real MeasureTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {n : ℕ} [NeZero n] {U P T : SquareMatrix n} {L : Line n}

lemma mark_mem (T : SquareMatrix n) :
    MemLp (mark T) 2 (lineLaw n) :=
  (memLp_two_iff_integrable_sq (mark_continuous T).aestronglyMeasurable).mpr
    (Coherent.integrable_cont ((mark_continuous T).pow 2))

lemma freshLog_linear (hn : 1 < n) (hu : Uᴴ*U=1) (hl : IsLine L) (j : Fin n) (x : ℝ) :
    |freshLog x U j L - x*mark (slit U j) L| ≤ 4*x^2 := by
  have hp := abs_le.mp (increment_linear hu hl x j)
  have hq := abs_le.mp (siteMean_linear hn j x)
  unfold freshLog
  rw [abs_le]
  constructor <;> linarith only [hp.1,hp.2,hq.1,hq.2]

theorem siteVariance_le (hn : 1 < n) (j : Fin n) (x : ℝ) :
    siteVariance x j ≤ 32*x^4 + 2*x^2/((n:ℝ)*(n+1)) := by
  have hu : (1:SquareMatrix n)ᴴ*1=1 := by simp
  have hi := (freshLog_mem hu x j).integrable_sq
  have hm := (mark_mem (slit 1 j)).integrable_sq
  have he := mark_second hn (slit_star hu j) (slit_trace hu j)
  have h₁ : siteVariance x j ≤
      ∫ L, 32*x^4 + 2*x^2 * mark (slit 1 j) L^2 ∂lineLaw n := by
    apply integral_mono_ae hi (show Integrable (fun L => 32*x^4 +
      2*x^2 * mark (slit 1 j) L ^2) (lineLaw n) from
        (integrable_const _).add (hm.const_mul _))
    filter_upwards [lineLaw_line (n:=n)] with L hl
    have hq := pow_le_pow_left₀ (abs_nonneg _) (freshLog_linear hn hu hl j x) 2
    rw [sq_abs] at hq
    linarith only [hq,sq_nonneg (freshLog x 1 j L - 2*x*mark (slit 1 j) L)]
  rw [integral_add (integrable_const _) (hm.const_mul _),integral_const,probReal_univ,one_smul,
    integral_const_mul] at h₁
  rw [div_eq_mul_one_div]
  exact h₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by positivity)))

def frozenError (x y : ℝ) (U T : SquareMatrix n) (j : Fin n) (L : Line n) :=
  freshLog x U j L - y * mark T L

lemma frozenError_mem (hu : Uᴴ*U=1) (T : SquareMatrix n) (x y : ℝ) (j : Fin n) :
    MemLp (frozenError x y U T j) 2 (lineLaw n) :=
  (freshLog_mem hu x j).sub ((mark_mem T).const_mul y)

lemma frozenError_mean (hn : 1 < n) (hu : Uᴴ*U=1) (ht : trace T=1) (x y : ℝ) (j : Fin n) :
    (∫ L, frozenError x y U T j L ∂lineLaw n) = 0 := by
  simp only [frozenError]
  rw [integral_sub ((freshLog_mem hu x j).integrable (by norm_num)) ((mark_integrable _).const_mul _),
    integral_const_mul,mark_mean hn ht,freshLog_mean hu,mul_zero,sub_zero]

private lemma sum_square (a b c : ℝ) :
    (a+b+c)^2 ≤ 3*(a^2+b^2+c^2) := by
  linarith only [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a)]

private lemma frozen_point (hn : 1 < n) (hu : Uᴴ*U=1) (hl : IsLine L)
    (x y : ℝ) (j : Fin n) (T : SquareMatrix n) :
    frozenError x y U T j L ^ 2 ≤ 48*x^4 + 3*(x-y)^2*mark (slit U j) L ^ 2 +
      3*y^2*(scalar (slit U j) L.val - scalar T L.val)^2 := by
  have he := pow_le_pow_left₀ (abs_nonneg _) (freshLog_linear hn hu hl j x) 2
  rw [sq_abs] at he
  have h := sum_square (freshLog x U j L-x*mark (slit U j) L)
    ((x-y)*mark (slit U j) L) (y*(mark (slit U j) L-mark T L))
  have hv : scalar (slit U j) L.val - scalar T L.val = mark (slit U j) L - mark T L := by
    rw [mark,mark,sub_sub_sub_cancel_right]
  rw [hv,frozenError]
  linarith only [h,he]

theorem frozenError_square (hn : 1 < n) (hu : Uᴴ*U=1) (ht : IsStarProjection T) (h₁ : trace T=1)
    (x y : ℝ) (j : Fin n) :
    (∫ L, frozenError x y U T j L^2 ∂lineLaw n) ≤
      48*x^4 + 3*(x-y)^2/((n:ℝ)*(n+1)) + 6*y^2/((n:ℝ)*(n+1))*(1-scalar T (slit U j)) := by
  have hu' := slit_star hu j
  have hm := (mark_mem (slit U j)).integrable_sq
  have hd : Integrable (fun L => (scalar (slit U j) L.val - scalar T L.val)^2) (lineLaw n) :=
    Coherent.integrable_cont (((scalar_left _).sub (scalar_left _)).pow 2)
  have hi := (frozenError_mem hu T x y j).integrable_sq
  have hs : Integrable (fun L => 48*x^4 + 3*(x-y)^2 * mark (slit U j) L ^2) (lineLaw n) :=
    (integrable_const (48*x^4)).add (hm.const_mul (3*(x-y)^2))
  have hv : Integrable (fun L => 48*x^4 + 3*(x-y)^2 * mark (slit U j) L ^2 +
      3*y^2*(scalar (slit U j) L.val - scalar T L.val)^2) (lineLaw n) := hs.add (hd.const_mul _)
  refine (integral_mono_ae hi hv
    (lineLaw_line.mono fun L hl => frozen_point hn hu hl x y j T)).trans ?_
  rw [integral_add hs (hd.const_mul _),integral_add (integrable_const _) (hm.const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_const_mul,
    line_delta hn hu' ht (slit_trace hu j) h₁]
  have he := mul_le_mul_of_nonneg_left (mark_second hn hu' (slit_trace hu j))
    (by positivity : 0 ≤ 3*(x-y)^2)
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
