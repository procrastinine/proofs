module

public import Mbl.Transport.Tilt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Comparing imaginary-time evolutions

For two generators differing near a boundary, compare their actions on a
local test by evolving forward by one and backward by the other. The
bound retains the length of the remaining time interval in the exponential.
This allows a constant loss in the spatial exponent at each unit of time.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Thermal

open NormedSpace Mbl.Transport

variable {A : Type*} [CStarAlgebra A]

/-- Imaginary-time conjugation without a self-adjointness requirement. -/
def imag (G X : A) (t : ℝ) := exp (t • G) * X * exp ((-t) • G)

@[simp] theorem imag_zero (G X : A) : imag G X 0 = X := by simp [imag]

theorem imag_norm (G X : A) {t : ℝ} (ht : 0 ≤ t) :
    ‖imag G X t‖ ≤ Real.exp (2*‖G‖*t) * ‖X‖ := by
  have hl := (norm_mul_le _ X).trans
    (mul_le_mul_of_nonneg_right (exp_tilt_norm G t) (norm_nonneg _))
  refine (norm_mul_le _ _).trans
    ((mul_le_mul hl (exp_tilt_norm G (-t)) (norm_nonneg _) (by positivity)).trans_eq ?_)
  rw [abs_neg, abs_of_nonneg ht, show 2*‖G‖*t = t*‖G‖+t*‖G‖ by ring, Real.exp_add]
  ring

theorem imag_derivative (G X : A) (t : ℝ) :
    HasDerivAt (imag G X) (G * imag G X t - imag G X t * G) t := by
  have h : HasDerivAt (fun s : ℝ => exp ((-s) • G))
      (exp ((-t) • G) * (-G)) t := by
    simp_rw [neg_smul, ← smul_neg]
    exact hasDerivAt_exp_smul_const _ _
  convert ((hasDerivAt_exp_smul_const' G t).mul_const X).mul h using 1
  · rfl
  simp only [imag, mul_neg, mul_assoc, sub_eq_add_neg]

private lemma reverse_derivative (G H X : A) (t s : ℝ) :
    HasDerivAt (fun u => imag H (imag G X u) (t-u))
      (imag H ((G-H) * imag G X s - imag G X s * (G-H)) (t-s)) s := by
  have hl : HasDerivAt (fun u : ℝ => exp ((t-u) • H))
      (-(exp ((t-s) • H) * H)) s := by
    simpa only [Function.comp_def, neg_one_smul] using
      (hasDerivAt_exp_smul_const H (t-s)).scomp s ((hasDerivAt_id' s).const_sub t)
  have hr : HasDerivAt (fun u : ℝ => exp ((-(t-u)) • H))
      (H * exp ((-(t-s)) • H)) s := by
    simpa only [Function.comp_def, Pi.neg_apply, neg_neg, one_smul] using
      (hasDerivAt_exp_smul_const' H (-(t-s))).scomp s ((hasDerivAt_id' s).const_sub t).neg
  convert (hl.mul (imag_derivative G X s)).mul hr using 1
  · rfl
  simp only [Pi.mul_apply, imag, mul_sub, sub_mul, add_mul, neg_mul, mul_assoc]
  abel

private lemma envelope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F D : ℝ → E} {P Q R t : ℝ} (ht : 0 ≤ t) (hP : 0 ≤ P)
    (hd : ∀ s, HasDerivAt F (D s) s)
    (hb : ∀ s ∈ Set.Ico 0 t, ‖D s‖ ≤ P * (Real.exp (Q + R*s) * R)) :
    ‖F t - F 0‖ ≤ P * Real.exp (Q + R*t) := by
  have hf : Continuous F := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  have he (s : ℝ) : HasDerivAt (fun u => P * Real.exp (Q + R*u))
      (P * (Real.exp (Q + R*s) * R)) s := by
    simpa only [mul_one] using
      ((((hasDerivAt_id' s).const_mul R).const_add Q).exp.const_mul P)
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := t)
    (hf.sub continuous_const).continuousOn (fun s _ => ((hd s).sub_const (F 0)).hasDerivWithinAt)
    (show ‖F 0 - F 0‖ ≤ P * Real.exp (Q + R*0) by rw [sub_self, norm_zero]; positivity)
    he hb (x := t) ⟨ht,le_rfl⟩

theorem imag_step {G H X : A} {t P Q R L : ℝ} (ht : 0 ≤ t)
    (hP : 0 ≤ P) (hQ : 2 * ‖H‖ ≤ Q)
    (h : ∀ s ∈ Set.Ico 0 t, ‖(G-H) * imag G X s - imag G X s * (G-H)‖ ≤
      P * (Real.exp ((Q+R)*s - L) * R)) :
    ‖imag H X t - imag G X t‖ ≤ P * Real.exp ((Q+R)*t - L) := by
  let F (s : ℝ) := imag H (imag G X s) (t-s)
  have he : ‖F t - F 0‖ ≤ P * Real.exp ((Q*t-L) + R*t) := by
    refine envelope ht hP (reverse_derivative G H X t) ?_
    intro s hs
    have hn : 0 ≤ t-s := sub_nonneg.mpr hs.2.le
    refine (imag_norm _ _ hn).trans ?_
    have hp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hQ hn)
    refine (mul_le_mul hp (h s hs) (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
    rw [show Q*t-L + R*s = Q*(t-s) + ((Q+R)*s-L) by ring, Real.exp_add]
    ring
  simpa only [F,sub_self,imag_zero,sub_zero,norm_sub_rev (imag G X t),
    show Q*t-L + R*t = (Q+R)*t-L by ring] using he

end Mbl.Heisenberg.Thermal
