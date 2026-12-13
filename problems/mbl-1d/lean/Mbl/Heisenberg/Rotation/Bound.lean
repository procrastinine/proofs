module

public import Mbl.Heisenberg.Rotation.Marks

/-!
# Product estimates for two samples

We bound a pair of coefficients by the same exponential envelope.
Measuring the secant in units of this envelope makes the derivative
cost additive in products. This also works on a disconnected set of
samples, without any bound between the two endpoints.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Real

/-- A common amplitude and a relative Lipschitz bound. -/
structure Bound (h D U : ℝ) (z w : ℂ) : Prop where
  left : ‖z‖ ≤ exp U
  right : ‖w‖ ≤ exp U
  diff : ‖z-w‖ ≤ D * exp U * h

namespace Bound

variable {h D U P V : ℝ} {z w v t : ℂ}

lemma mono (hz : Bound h D U z w) (hh : 0 ≤ h) (hd : D ≤ P) (hu : U ≤ V)
    (hp : 0 ≤ P) : Bound h P V z w := by
  have he := exp_le_exp.mpr hu
  exact ⟨hz.left.trans he,hz.right.trans he,hz.diff.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hd he (exp_pos _).le hp) hh)⟩

lemma mul (hz : Bound h D U z w) (hv : Bound h P V v t) :
    Bound h (D+P) (U+V) (z*v) (w*t) := by
  have he : z*v - w*t = (z-w)*v + w*(v-t) := by ring
  constructor
  · rw [norm_mul,exp_add]
    exact mul_le_mul hz.left hv.left (norm_nonneg _) (exp_pos _).le
  · rw [norm_mul,exp_add]
    exact mul_le_mul hz.right hv.right (norm_nonneg _) (exp_pos _).le
  rw [he,exp_add]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have h₁ := mul_le_mul_of_nonneg_right hz.diff (exp_pos V).le
  have h₂ := mul_le_mul_of_nonneg_left hv.diff (exp_pos U).le
  exact (add_le_add
    ((mul_le_mul_of_nonneg_left hv.left (norm_nonneg _)).trans h₁)
    ((mul_le_mul_of_nonneg_right hz.right (norm_nonneg _)).trans h₂)).trans_eq (by ring)

lemma constant {c : ℂ} (hc : ‖c‖ ≤ 1) (h : ℝ) : Bound h 0 0 c c :=
  ⟨by simpa using hc,by simpa using hc,by simp⟩

lemma neg (hz : Bound h D U z w) : Bound h D U (-z) (-w) := by
  refine ⟨by simpa using hz.left,by simpa using hz.right,?_⟩
  rw [neg_sub_neg,norm_sub_rev]
  exact hz.diff

lemma add (hz : Bound h D U z w) (hv : Bound h D U v t) :
    Bound h D (U+1) (z+v) (w+t) := by
  have he : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  have ha : exp U + exp U ≤ exp (U+1) := by
    rw [exp_add,← mul_two]
    exact mul_le_mul_of_nonneg_left he (exp_pos _).le
  refine ⟨(norm_add_le _ _).trans ((add_le_add hz.left hv.left).trans ha),
    (norm_add_le _ _).trans ((add_le_add hz.right hv.right).trans ha),?_⟩
  rw [show z+v-(w+t) = z-w + (v-t) by ring]
  refine (norm_add_le _ _).trans ((add_le_add hz.diff hv.diff).trans ?_)
  rw [exp_add]
  have hp := (norm_nonneg _).trans hz.diff
  linarith [mul_le_mul_of_nonneg_left he hp]

lemma signed (hz : Bound h D U z w) (a : Bool) :
    Bound h D U (Tree.signed a z) (Tree.signed a w) := by
  have hr : Bound h D U (z.re:ℂ) (w.re:ℂ) := by
    constructor
    · simpa only [Complex.norm_real,Real.norm_eq_abs] using (Complex.abs_re_le_norm z).trans hz.left
    · simpa only [Complex.norm_real,Real.norm_eq_abs] using (Complex.abs_re_le_norm w).trans hz.right
    rw [← Complex.ofReal_sub,← Complex.sub_re,Complex.norm_real,Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans hz.diff
  cases a
  · exact hr
  · exact hr.neg

lemma reciprocal {a c L : ℝ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hd : |a-c| ≤ D*h)
    (hb : |a⁻¹| ≤ exp L) (hb' : |c⁻¹| ≤ exp L)
    (hp : |a⁻¹| * |c⁻¹| ≤ exp L) :
    Bound h D L ((a⁻¹:ℝ):ℂ) ((c⁻¹:ℝ):ℂ) := by
  refine ⟨by simpa only [Complex.norm_real,Real.norm_eq_abs] using hb,
    by simpa only [Complex.norm_real,Real.norm_eq_abs] using hb',?_⟩
  have he : a⁻¹ - c⁻¹ = (c-a)*(a⁻¹*c⁻¹) := by field_simp
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,he,abs_mul,abs_mul,abs_sub_comm]
  exact (mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans
    ((mul_le_mul_of_nonneg_right hd (exp_pos _).le).trans_eq (by ring))

lemma kernel_bound {f g : Corner → ℝ} (m : Mode) (hh : 0 ≤ h) (hu : 0 ≤ U) (hd : 0 ≤ D)
    (hf : ∀ c, Bound h D U (f c : ℂ) (g c : ℂ)) :
    Bound h (3*D) (3*U+1) (kernel m f : ℂ) (kernel m g : ℂ) := by
  cases m
  · exact (hf _).mono hh (by linarith) (by linarith) (by positivity)
  · simp only [kernel,Complex.ofReal_neg,Complex.ofReal_mul]
    exact ((hf _).mul (hf _)).neg.mono hh (by linarith) (by linarith) (by positivity)
  · simp only [kernel,Complex.ofReal_mul,Complex.ofReal_add]
    exact (((hf _).mul (hf _)).mul ((hf _).add (hf _))).mono hh
      (by linarith) (by linarith) (by positivity)

end Bound

end Mbl.Heisenberg.Rotation
