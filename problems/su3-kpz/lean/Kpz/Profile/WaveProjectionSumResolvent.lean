module

public import Kpz.Profile.WaveProjectionSumEntropy

/-!
# Quadratic representation of the resolvent

The inverse of left multiplication by B plus t times right
multiplication by X can be evaluated entry by entry. Completing
the square identifies the resulting quadratic form as the
maximum of expressions linear in (X,B).
-/

@[expose] public section

noncomputable section

open Matrix NormedSpace
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.ProjectionSum

variable {n : ℕ}

variable {B X : Operator n} (hb : B.PosDef) (hx : X.PosDef)

def form (X B Z : Operator n) (t : ℝ) :=
  2*pairing Z X - pairing Z (B * Z) - t*pairing Z (Z * X)

def cost (b x t : ℝ) := x^2/(b+t*x) - x/(1+t)

def kernel (hb : B.PosDef) (hx : X.PosDef) (t : ℝ) :=
  ∑ i, ∑ j, overlapWeight hb.isHermitian hx.isHermitian i j *
    cost (hb.isHermitian.eigenvalues i) (hx.isHermitian.eigenvalues j) t

private lemma complete {b x t : ℝ} (hb : 0 < b) (hx : 0 < x) (ht : 0 ≤ t)
    (z w : ℂ) :
    Complex.normSq w * cost b x t -
      (2*(x*dot z w) - b*Complex.normSq z - t*(x*Complex.normSq z) -
        x*Complex.normSq w/(1+t)) =
    (b+t*x)*Complex.normSq (z - w * ((x/(b+t*x) : ℝ) : ℂ)) := by
  have ha : 0 < b+t*x := by positivity
  simp only [cost,dot,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  field_simp
  ring

theorem gap (Z : Operator n) {t : ℝ} (ht : 0 ≤ t) :
    kernel hb hx t - (form X B Z t - tr X/(1+t)) =
    ∑ i, ∑ j, (hb.isHermitian.eigenvalues i + t*hx.isHermitian.eigenvalues j) *
      Complex.normSq (coord hb.isHermitian hx.isHermitian Z i j -
        coord hb.isHermitian hx.isHermitian 1 i j *
          ((hx.isHermitian.eigenvalues j /
            (hb.isHermitian.eigenvalues i+t*hx.isHermitian.eigenvalues j) : ℝ) : ℂ)) := by
  let hB := hb.isHermitian
  let hX := hx.isHermitian
  rw [form,pair_sum hB hX Z X,pair_sum hB hX Z (B * Z),pair_sum hB hX Z (Z * X),tr_X hB hX]
  simp only [kernel,Finset.mul_sum,Finset.sum_div,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [overlap,coord_B,coord_X,mul_comm (↑(hB.eigenvalues i) : ℂ),dot_mul,dot_mul,
    dot_mul,dot_self]
  exact complete (hb.eigenvalues_pos i) (hx.eigenvalues_pos j) ht _ _

theorem form_le (Z : Operator n) {t : ℝ} (ht : 0 ≤ t) :
    form X B Z t - tr X/(1+t) ≤ kernel hb hx t := by
  rw [← sub_nonneg,gap hb hx Z ht]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (add_nonneg (hb.eigenvalues_pos i).le (mul_nonneg ht
      (hx.eigenvalues_pos j).le)) (Complex.normSq_nonneg _)

theorem optimal_form {t : ℝ} (ht : 0 ≤ t) :
    ∃ Z, kernel hb hx t = form X B Z t - tr X/(1+t) := by
  let hB := hb.isHermitian
  let hX := hx.isHermitian
  let D : Operator n := Matrix.of (fun i j => coord hB hX 1 i j *
    ((hX.eigenvalues j/(hB.eigenvalues i+t*hX.eigenvalues j) : ℝ) : ℂ))
  refine ⟨basis hB * D * (basis hX)ᴴ,sub_eq_zero.mp ?_⟩
  rw [gap hb hx _ ht,onto]
  simp [D]

variable {Y C : Operator n} {a b : ℝ}

lemma affine_form (t : ℝ) (Z : Operator n) :
    form (a • X + b • Y) (a • B + b • C) Z t -
      tr (a • X + b • Y)/(1+t) =
    a * (form X B Z t - tr X/(1+t)) +
      b * (form Y C Z t - tr Y/(1+t)) := by
  simp only [form,mul_add,add_mul,smul_mul_assoc,mul_smul_comm,
    pairing_add,pairing_smul,tr_add,tr_smul]
  ring

lemma kernel_mixture (hc : C.PosDef) (hy : Y.PosDef) (ha : 0 ≤ a) (hb' : 0 ≤ b)
    (h₁ : (a • B + b • C).PosDef) (h₂ : (a • X + b • Y).PosDef)
    {t : ℝ} (ht : 0 ≤ t) :
    kernel h₁ h₂ t ≤ a*kernel hb hx t + b*kernel hc hy t := by
  obtain ⟨Z,hZ⟩ := optimal_form h₁ h₂ ht
  rw [hZ,affine_form]
  exact add_le_add (mul_le_mul_of_nonneg_left (form_le hb hx Z ht) ha)
    (mul_le_mul_of_nonneg_left (form_le hc hy Z ht) hb')

end Kpz.Profile.UniformColour.Certificate.Square.ProjectionSum
