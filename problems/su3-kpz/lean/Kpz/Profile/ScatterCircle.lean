import Kpz.Profile.ScatterDegree
import Kpz.Profile.ScatterVariation

/-!
# Total variation over one period of rotation

Two Cayley charts suffice for a complete period. In either chart the
degrees of the real and imaginary parts of an output entry are bounded
by `16 m d` and its absolute value is at most one. The resulting bound
on variation is linear in the number of labels. The generator may be
any orthogonal projection.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Set Real
open scoped ComplexConjugate ENNReal

namespace Kpz.Profile.Scatter

variable {α d : Type} [Fintype d] [DecidableEq d] [Nonempty d]

lemma plane_entry_le (P : Plane d) (i j : d) : ‖P.val i j‖ ≤ 1 := by
  have hp : P.valᴴ = P.val := P.property.isSelfAdjoint
  have he : (∑ k, ‖P.val i k‖ ^ 2) = (P.val i i).re := by
    have h : P.val * P.valᴴ = P.val := by rw [hp, P.property.isIdempotentElem.eq]
    conv_rhs => rw [← h, Matrix.mul_apply]
    simp only [conjTranspose_apply, Complex.star_def, Complex.mul_conj', Complex.re_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have h (k : d) : ‖P.val i k‖ ^ 2 ≤ ‖P.val i i‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [← he]
    exact Finset.single_le_sum (f := fun k => ‖P.val i k‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ k)
  have hdiag : ‖P.val i i‖ ≤ 1 := by nlinarith [h i]
  nlinarith [h j]

/-- Act by a scalar on a plane and by one on its orthogonal complement. -/
def phaseAction (E : Plane d) (c : ℂ) : Matrix d d ℂ :=
  1 - E.val + c • E.val

lemma phaseAction_mul (E : Plane d) (a b : ℂ) :
    phaseAction E a * phaseAction E b = phaseAction E (a * b) := by
  simp only [phaseAction, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, E.property.isIdempotentElem.eq]
  module

/-- `exp(i θ E)` in the two eigenspaces of a projection. -/
def angular (E : Plane d) (θ : ℝ) : Matrix d d ℂ :=
  phaseAction E (Complex.exp ((θ : ℂ) * Complex.I))

lemma angular_unitary (E : Plane d) (θ : ℝ) : (angular E θ)ᴴ * angular E θ = 1 := by
  have he : E.valᴴ = E.val := E.property.isSelfAdjoint
  have h (z : ℂ) : (phaseAction E z)ᴴ = phaseAction E (conj z) := by
    rw [phaseAction, phaseAction, conjTranspose_add, conjTranspose_sub, conjTranspose_one,
      conjTranspose_smul, he, Complex.star_def]
  rw [angular, h, phaseAction_mul, Complex.conj_mul', Complex.norm_exp_ofReal_mul_I]
  simp [phaseAction]

lemma angular_add (E : Plane d) (θ φ : ℝ) :
    angular E θ * angular E φ = angular E (θ + φ) := by
  rw [angular, angular, angular, phaseAction_mul, Complex.ofReal_add, add_mul, Complex.exp_add]

private lemma phase_tan {x : ℝ} (hx : x ∈ Ioo (-(π / 2)) (π / 2)) :
    phaseDen (tan x) * Complex.exp (((2 * x : ℝ) : ℂ) * Complex.I) =
      1 + Complex.I * (tan x : ℂ) := by
  have hcos : (cos x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (cos_pos_of_mem_Ioo hx).ne'
  have h₁ : phaseDen (tan x) * (cos x : ℂ) = Complex.exp ((-(x : ℂ)) * Complex.I) := by
    rw [phaseDen, tan_eq_sin_div_cos, Complex.ofReal_div, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    field_simp
    ring
  have h₂ : (1 + Complex.I * (tan x : ℂ)) * (cos x : ℂ) =
      Complex.exp ((x : ℂ) * Complex.I) := by
    rw [tan_eq_sin_div_cos, Complex.ofReal_div, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    field_simp
  apply mul_right_cancel₀ hcos
  rw [mul_right_comm, h₁, h₂, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma rotation_angular (E : Plane d) {x : ℝ} (hx : x ∈ Ioo (-(π / 2)) (π / 2)) :
    rotation E (tan x) = angular E (2 * x) := by
  have he : rotationNum E (tan x) = phaseDen (tan x) • angular E (2 * x) := by
    rw [rotationNum, angular, phaseAction, smul_add, smul_smul, phase_tan hx, phaseDen]
    module
  rw [rotation, he, smul_smul, inv_mul_cancel₀ (phaseDen_ne _), one_smul]

variable [DecidableEq α]

/-- Vary only label `u` by the rotation with angle `θ`. -/
def varyAngle (P : α → Plane d) (u : α) (E : Plane d) (θ : ℝ) : α → Plane d :=
  Function.update P u
    ⟨rotate (angular E θ) (P u).val, rotate_proj (angular_unitary E θ) (P u).property⟩

lemma varyAngle_add (P : α → Plane d) (u : α) (E : Plane d) (θ φ : ℝ) :
    varyAngle (varyAngle P u E φ) u E θ = varyAngle P u E (θ + φ) := by
  funext k
  by_cases h : k = u
  · subst k
    apply Subtype.ext
    simp only [varyAngle, Function.update_self, ← rotate_comp, angular_add]
  · simp only [varyAngle, Function.update_of_ne h]

lemma vary_tan (P : α → Plane d) (u : α) (E : Plane d)
    {x : ℝ} (hx : x ∈ Ioo (-(π / 2)) (π / 2)) :
    vary P u E (tan x) = varyAngle P u E (2 * x) := by
  funext k
  by_cases h : k = u
  · subst k
    apply Subtype.ext
    simp only [vary, varyAngle, Function.update_self, rotation_angular E hx]
  · simp only [vary, varyAngle, Function.update_of_ne h]

private lemma variation_half {F : (α → Plane d) → ℝ} (u : α) (E : Plane d) {C : ℝ≥0∞}
    (h : ∀ P, eVariationOn (fun t => F (vary P u E t)) univ ≤ C)
    (P : α → Plane d) (a : ℝ) :
    eVariationOn (fun θ => F (varyAngle P u E θ)) (Icc a (a + π)) ≤ C := by
  let b := a + π / 2
  let t (θ : ℝ) := (θ - b) / 2
  let Q := varyAngle P u E b
  let g x := F (vary Q u E x)
  have ht {θ : ℝ} (hθ : θ ∈ Icc a (a + π)) : t θ ∈ Ioo (-(π / 2)) (π / 2) := by
    unfold t b
    constructor <;> linarith [hθ.1, hθ.2, pi_pos]
  have he : EqOn (fun θ => F (varyAngle P u E θ)) (g ∘ (tan ∘ t)) (Icc a (a + π)) := by
    intro θ hθ
    change F (varyAngle P u E θ) = F (vary Q u E (tan (t θ)))
    rw [vary_tan Q u E (ht hθ), show Q = varyAngle P u E b from rfl, varyAngle_add,
      show 2 * t θ + b = θ by unfold t; ring]
  have hm : MonotoneOn (tan ∘ t) (Icc a (a + π)) := by
    intro v hv w hw hvw
    exact strictMonoOn_tan.monotoneOn (ht hv) (ht hw) (by unfold t; linarith)
  rw [eVariationOn.eq_of_eqOn he]
  exact (eVariationOn.comp_le_of_monotoneOn g _ hm (mapsTo_univ _ _)).trans (h Q)

/-- Bound on every complete period, without a singular Cayley endpoint. -/
theorem variation_period {F : (α → Plane d) → ℝ} (u : α) (E : Plane d) {C : ℝ≥0∞}
    (h : ∀ P, eVariationOn (fun t => F (vary P u E t)) univ ≤ C)
    (P : α → Plane d) (a : ℝ) :
    eVariationOn (fun θ => F (varyAngle P u E θ)) (Icc a (a + 2 * π)) ≤ C + C := by
  have he := eVariationOn.Icc_add_Icc (fun θ => F (varyAngle P u E θ))
    (show a ≤ a + π by linarith [pi_pos]) (show a + π ≤ a + π + π by linarith [pi_pos])
    (mem_univ _)
  simp only [univ_inter] at he
  rw [show a + 2 * π = a + π + π by ring, ← he]
  exact add_le_add (variation_half u E h P a) (variation_half u E h P (a + π))


variable {s : α → RowLabel} {I R : List α} {T : (α → Plane d) → α → Plane d}

private lemma coordinate_variation (hI : Separated s I) (hT : Reorders s I R T)
    (P : α → Plane d) (u : α) (E : Plane d) {k : α} (hk : k ∈ R) (i j : d) (a : ℝ)
    (part : ℂ → ℝ) (hb : ∀ z, |part z| ≤ ‖z‖)
    (hdegree : ∀ {n : ℕ} {f : ℝ → ℂ}, RatioBound n f →
      RatioBound (2 * n) (fun t => (part (f t) : ℂ))) :
    eVariationOn (fun θ => part ((T (varyAngle P u E θ) k).val i j)) (Icc a (a + 2 * π)) ≤
      ENNReal.ofReal (64 * (R.length : ℝ) * Fintype.card d) := by
  let n := 2 * (8 * R.length * Fintype.card d)
  let F (p : α → Plane d) := part ((T p k).val i j)
  have hv (p : α → Plane d) : eVariationOn (fun t => F (vary p u E t)) univ ≤
      ENNReal.ofReal (2 * 1 * (n : ℝ)) := by
    have h : RatioBound n (fun t => (F (vary p u E t) : ℂ)) :=
      hdegree (permutation_degree s p u E hI hT hk i j)
    exact h.variation (by norm_num) (fun t => (hb _).trans (plane_entry_le _ _ _))
  refine (variation_period u E hv P a).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  unfold n
  push_cast
  ring

/-- Every entry of every output plane has bounded variation over a full
period of one input rotation, uniformly in the input, position, widths,
and rapidities. The same bound holds for the real and imaginary parts. -/
theorem permutation_variation (hI : Separated s I) (hT : Reorders s I R T)
    (P : α → Plane d) (u : α) (E : Plane d) {k : α} (hk : k ∈ R) (i j : d) (a : ℝ) :
    let f (θ : ℝ) := (T (varyAngle P u E θ) k).val i j
    let B := ENNReal.ofReal (64 * (R.length : ℝ) * Fintype.card d)
    eVariationOn (fun θ => (f θ).re) (Icc a (a + 2 * π)) ≤ B ∧
    eVariationOn (fun θ => (f θ).im) (Icc a (a + 2 * π)) ≤ B := by
  exact ⟨coordinate_variation hI hT P u E hk i j a Complex.re Complex.abs_re_le_norm
      (fun h => h.realPart),
    coordinate_variation hI hT P u E hk i j a Complex.im Complex.abs_im_le_norm
      (fun h => h.imagPart)⟩

end Kpz.Profile.Scatter
