import Kpz.Profile.ScatterRational
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ChebyshevGauss

/-!
# A finite cosine expansion on the unit interval

For a polynomial in cos θ, the i-th harmonic has variation at
most i² times the variation of cos θ itself. We use this estimate
all the way to the endpoints.
-/

noncomputable section

open Polynomial Polynomial.Chebyshev Real Finset

namespace Kpz.Profile.Scatter.Cosine

lemma sin_mul_bound (i : ℕ) (x : ℝ) : |sin (i*x)| ≤ (i:ℝ)*|sin x| := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.cast_succ,add_mul,one_mul,sin_add,add_mul,one_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ih
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)

lemma cos_mul_bound (i : ℕ) (x y : ℝ) :
    |cos (i*x) - cos (i*y)| ≤ (i:ℝ)^2 * |cos x - cos y| := by
  rw [cos_sub_cos,cos_sub_cos,← mul_add,← mul_sub,mul_div_assoc,mul_div_assoc (i:ℝ) (x-y) 2]
  simp only [abs_mul]
  calc
    _ ≤ |(-2:ℝ)| * (i*|sin ((x+y)/2)|) * (i*|sin ((x-y)/2)|) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (sin_mul_bound i _) (abs_nonneg _))
        (sin_mul_bound i _) (abs_nonneg _) (by positivity)
    _ = _ := by ring

def wave (i : ℕ) (x : ℝ) := (cos (i*x):ℂ)

lemma wave_norm (i : ℕ) (x : ℝ) : ‖wave i x‖ ≤ 1 := by
  rw [wave,Complex.norm_real,Real.norm_eq_abs]
  exact abs_cos_le_one _

lemma wave_sub (i : ℕ) (x y : ℝ) : ‖wave i x - wave i y‖ ≤ (i:ℝ)^2 * |cos x - cos y| := by
  rw [wave,wave,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact cos_mul_bound i x y

lemma expansion {N : ℕ} {f : ℝ → ℂ} (h : PolyBound N f) :
    ∃ c : ℕ → ℂ, ∀ x : ℝ, f (cos x) = ∑ i ∈ range (N+1), c i * wave i x := by
  obtain ⟨P,hP,hf⟩ := h
  have hmem : P ∈ degreeLT ℂ (N+1) := by
    rw [mem_degreeLT]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hP)
  rw [← Sequence.span_degreeLT (chebyshevTSequence ℂ) (by simp),
    show Set.Iio (N+1) = (range (N+1) : Set ℕ) by ext; simp,
    Submodule.mem_span_image_finset_iff_exists_fun'] at hmem
  obtain ⟨c,rfl⟩ := hmem
  refine ⟨c,fun x => ?_⟩
  rw [← hf,eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  simp only [eval_smul,smul_eq_mul,chebyshevTSequence,wave,Complex.ofReal_cos,
    T_complex_cos,Complex.ofReal_mul,Complex.ofReal_natCast,Int.cast_natCast]

end Kpz.Profile.Scatter.Cosine
