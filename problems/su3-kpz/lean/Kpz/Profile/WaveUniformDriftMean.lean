import Kpz.Profile.WaveUniformRayLaw

/-!
# The drift of a logarithmic quotient

The coefficient of the quadratic drift follows from the first two
Haar moments. We keep the exact mean as the centering at a single
site. Its difference from the quadratic expression sums to an error
controlled by the largest width.
-/

noncomputable section

open Matrix Real MeasureTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {n : ℕ} [NeZero n] {U P : SquareMatrix n}

private def approximation (x : ℝ) (P : SquareMatrix n) (L : Line n) :=
  let t := scalar P L.val
  t*x + (t-t^2)*x^2

private lemma approximation_integrable (x : ℝ) (P : SquareMatrix n) :
    Integrable (approximation x P) (lineLaw n) :=
  Coherent.integrable_cont (((scalar_left P).mul continuous_const).add
    (((scalar_left P).sub ((scalar_left P).pow 2)).mul continuous_const))

private lemma approximation_mean (hn : 1 < n) (hp : IsStarProjection P) (x : ℝ) :
    (∫ L, approximation x P L ∂lineLaw n) =
      (trace P).re/n*x + ((trace P).re/n -
      ((trace P).re + (trace P).re^2)/((n:ℝ)*(n+1)))*x^2 := by
  have hi := Coherent.integrable_cont (ν:=lineLaw n) (scalar_left P)
  have hs : Integrable (fun L => scalar P L.val ^2) (lineLaw n) :=
    Coherent.integrable_cont ((scalar_left P).pow 2)
  have h₁ : P.IsHermitian := hp.isSelfAdjoint
  have h₂ : work P = (trace P).re := by rw [work,hp.isIdempotentElem.eq]
  simp only [approximation]
  rw [integral_add (hi.mul_const _) ((hi.sub' hs).mul_const _),integral_mul_const,
    integral_mul_const,integral_sub hi hs,line_scalar hn,line_second hn h₁,h₂]

def rankDrift (x : ℝ) (j : Fin n) :=
  ((n:ℝ) - 2*j.val - 1)*clock n x

private lemma difference_mean (hn : 1 < n) (hu : Uᴴ*U=1) (j : Fin n) (x : ℝ) :
    (∫ L, approximation x (screen U j.isLt) L -
      approximation x (screen U j.isLt.le) L - x/n ∂lineLaw n) =
      rankDrift x j := by
  have hi := approximation_integrable x (screen U j.isLt)
  have hs := approximation_integrable x (screen U j.isLt.le)
  rw [integral_sub (hi.sub' hs) (integrable_const _),integral_sub hi hs,
    approximation_mean hn (screen_star hu _),approximation_mean hn (screen_star hu _),
    screen_trace hu,screen_trace hu,integral_const,probReal_univ,one_smul,rankDrift,clock]
  simp only [Complex.natCast_re,Nat.cast_succ,Complex.add_re,Complex.one_re]
  have hp : 0 < (n:ℝ) := by positivity
  field_simp
  ring

theorem siteMean_quadratic (hn : 1 < n) (j : Fin n) (x : ℝ) :
    |siteMean x j - rankDrift x j| ≤ 4*|x|^3 := by
  have hu : (1:SquareMatrix n)ᴴ * 1 = 1 := by simp
  have hi := approximation_integrable x (screen 1 j.isLt)
  have hs := approximation_integrable x (screen 1 j.isLt.le)
  have hf := (increment_mem hu x j).integrable (by norm_num)
  rw [siteMean,← difference_mean hn hu j x,← integral_sub hf ((hi.sub' hs).sub' (integrable_const _)),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C:=4*|x|^3) ?_).trans_eq (by simp)
  filter_upwards [lineLaw_line (n:=n)] with L hL
  have h₁ := stretch_quadratic (scalar_range (screen_star hu j.isLt) hL) x
  have h₂ := stretch_quadratic (scalar_range (screen_star hu j.isLt.le) hL) x
  simp only [Real.norm_eq_abs,increment,approximation,abs_le]
  rw [abs_le] at h₁ h₂
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

lemma mark_integrable (P : SquareMatrix n) : Integrable (mark P) (lineLaw n) :=
  Coherent.integrable_cont (mark_continuous _)

theorem mark_mean (hn : 1 < n) (ht : trace P = 1) : (∫ L, mark P L ∂lineLaw n) = 0 := by
  unfold mark
  rw [integral_sub (Coherent.integrable_cont (scalar_left _)) (integrable_const _),line_scalar hn,
    ht,Complex.one_re,integral_const,probReal_univ,one_smul,sub_self]

lemma mark_second (hn : 1 < n) (hp : IsStarProjection P) (ht : trace P = 1) :
    (∫ L, mark P L^2 ∂lineLaw n) ≤ 1/((n:ℝ)*(n+1)) := by
  have hi := Coherent.integrable_cont (ν:=lineLaw n) (scalar_left P)
  have hs : Integrable (fun L => scalar P L.val ^2) (lineLaw n) :=
    Coherent.integrable_cont ((scalar_left P).pow 2)
  have h₁ : P.IsHermitian := hp.isSelfAdjoint
  have h₂ : work P = 1 := by rw [work,hp.isIdempotentElem.eq,ht,Complex.one_re]
  simp only [mark,sub_sq]
  rw [integral_add (hs.sub' ((hi.const_mul _).mul_const _)) (integrable_const _),
    integral_sub hs ((hi.const_mul _).mul_const _), integral_mul_const,integral_const_mul,
    line_scalar hn,line_second hn h₁,h₂,ht,Complex.one_re,integral_const,probReal_univ,one_smul]
  have h₀ : 0 < (n:ℝ) := by positivity
  field_simp
  linarith

theorem siteMean_linear (hn : 1 < n) (j : Fin n) (x : ℝ) :
    |siteMean x j| ≤ 2*x^2 := by
  have hu : (1:SquareMatrix n)ᴴ * 1 = 1 := by simp
  have h₀ := mark_mean hn (slit_trace hu j)
  have hf := (increment_mem hu x j).integrable (by norm_num)
  have he : siteMean x j =
      ∫ L, increment x 1 j L - x*mark (slit 1 j) L ∂lineLaw n := by
    rw [integral_sub hf ((mark_integrable _).const_mul _),integral_const_mul,h₀,mul_zero,sub_zero]
    rfl
  rw [he,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C:=2*x^2) ?_).trans_eq (by simp)
  exact lineLaw_line.mono fun _ hl => by rw [Real.norm_eq_abs]; exact increment_linear hu hl x j

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
