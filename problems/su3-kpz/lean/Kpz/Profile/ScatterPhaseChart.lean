import Kpz.Profile.ScatterHomogeneous
import Kpz.Profile.ScatterCircle

/-!
# The angular chart for a rotating plane

A Cayley parameter gives every phase except −1. Real-axis quotients
therefore yield polynomial identities on the unit circle whose
denominators are nonzero off this single point.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Polynomial Matrix
open scoped ComplexConjugate

namespace Kpz.Profile.Scatter

def phasePoint (θ : ℝ) := Complex.exp ((θ : ℂ) * Complex.I)

lemma phase_norm (θ : ℝ) : ‖phasePoint θ‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma phase_sub_pi (θ : ℝ) : phasePoint (θ - Real.pi) = -phasePoint θ := by
  rw [phasePoint, Complex.ofReal_sub, sub_mul, sub_eq_add_neg, Complex.exp_add,
    Complex.exp_neg_pi_mul_I, mul_neg_one]
  rfl

private def topLinear : ℂ[X] := X - 1

private def bottomLinear : ℂ[X] := C Complex.I * (X + 1)

private lemma bottom_eval (z : ℂ) : bottomLinear.eval z = Complex.I * (z + 1) := by
  simp [bottomLinear]

private lemma cayley_real {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ t : ℝ, topLinear.eval z / bottomLinear.eval z = (t : ℂ) := by
  let x := topLinear.eval z / bottomLinear.eval z
  have h₀ : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have he : conj x = x := by
    unfold x
    rw [bottom_eval, topLinear, eval_sub, eval_X, eval_one, map_div₀, map_sub, map_mul, map_add,
      map_one, Complex.conj_I, ← Complex.inv_eq_conj hz]
    rw [← mul_div_mul_left _ _ h₀]
    have h₁ : z * (z⁻¹ - 1) = -(z - 1) := by rw [mul_sub, mul_inv_cancel₀ h₀, mul_one, neg_sub]
    have h₂ : z * (-Complex.I * (z⁻¹ + 1)) = -(Complex.I * (z + 1)) := by
      rw [mul_left_comm, mul_add z, mul_inv_cancel₀ h₀, mul_one, add_comm 1, neg_mul]
    rw [h₁, h₂, neg_div_neg_eq]
  refine ⟨x.re, Complex.ext rfl ?_⟩
  rw [Complex.ofReal_im]
  exact Complex.conj_eq_iff_im.mp he

variable {α d : Type} [Fintype d] [DecidableEq d] [Nonempty d] [DecidableEq α]

private lemma cayley_angular (E : Plane d) {θ t : ℝ} (hz : phasePoint θ ≠ -1)
    (ht : topLinear.eval (phasePoint θ) / bottomLinear.eval (phasePoint θ) = (t : ℂ)) :
    rotation E t = angular E θ := by
  let z := phasePoint θ
  have h₀ : z + 1 ≠ 0 := by simpa [eq_neg_iff_add_eq_zero] using hz
  rw [topLinear, eval_sub, eval_X, eval_one, bottom_eval] at ht
  have he : z - 1 = (t : ℂ) * (Complex.I * (z + 1)) :=
    (div_eq_iff (mul_ne_zero Complex.I_ne_zero h₀)).mp ht
  have hp : phaseDen t * z = 1 + Complex.I * t := by unfold phaseDen; linear_combination he
  have h : rotationNum E t = phaseDen t • angular E θ := by
    change rotationNum E t = phaseDen t • (1 - E.val + z • E.val)
    rw [rotationNum, smul_add, smul_smul, hp, phaseDen]
    module
  rw [rotation, h, smul_smul, inv_mul_cancel₀ (phaseDen_ne t), one_smul]

private lemma vary_phase (P : α → Plane d) (u : α) (E : Plane d) {θ t : ℝ}
    (hz : phasePoint θ ≠ -1)
    (ht : topLinear.eval (phasePoint θ) / bottomLinear.eval (phasePoint θ) = (t : ℂ)) :
    vary P u E t = varyAngle P u E θ := by
  funext k
  by_cases hk : k = u
  · subst k
    apply Subtype.ext
    simp only [vary, varyAngle, Function.update_self, cayley_angular E hz ht]
  simp only [vary, varyAngle, Function.update_of_ne hk]

/-- A polynomial identity on the full circle, with at most one
exception to nonvanishing of the denominator. -/
def PhaseChart (n : ℕ) (exception : ℂ) (f : ℝ → ℂ) : Prop :=
  ∃ p q : ℂ[X], p.natDegree ≤ n ∧ q.natDegree ≤ n ∧
    ∀ θ, p.eval (phasePoint θ) = q.eval (phasePoint θ) * f θ ∧
      (phasePoint θ ≠ exception → q.eval (phasePoint θ) ≠ 0)

lemma phase_chart {n : ℕ} {F : (α → Plane d) → ℂ} (P : α → Plane d) (u : α) (E : Plane d)
    (h : RatioBound n (fun t => F (vary P u E t))) :
    PhaseChart (n + 1) (-1) (fun θ => F (varyAngle P u E θ)) := by
  obtain ⟨_, _, ⟨p, hp, hfp⟩, ⟨q, hq, hfq⟩, hn, he⟩ := h
  have ha : topLinear.natDegree ≤ 1 := natDegree_sub_le _ _ |>.trans (by simp)
  have hb : bottomLinear.natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (by simp))
  refine ⟨_, _, homogenize1_degree p n ha hb, homogenize1_degree q n ha hb, ?_⟩
  intro θ
  by_cases hz : phasePoint θ = -1
  · have h₀ : bottomLinear.eval (phasePoint θ) = 0 := by rw [bottom_eval, hz]; simp
    rw [homogenize1_zero p n _ h₀, homogenize1_zero q n _ h₀, zero_mul]
    exact ⟨rfl, fun h => (h hz).elim⟩
  have h₀ : bottomLinear.eval (phasePoint θ) ≠ 0 := by
    rw [bottom_eval]
    exact mul_ne_zero Complex.I_ne_zero (by simpa [eq_neg_iff_add_eq_zero] using hz)
  obtain ⟨t, ht⟩ := cayley_real (phase_norm θ)
  rw [homogenize1_eval hp _ h₀, homogenize1_eval hq _ h₀, ht, hfp, hfq, he]
  dsimp only
  rw [vary_phase P u E hz ht, mul_right_comm]
  exact ⟨rfl, fun _ => mul_ne_zero (hn _) (pow_ne_zero _ h₀)⟩

end Kpz.Profile.Scatter
