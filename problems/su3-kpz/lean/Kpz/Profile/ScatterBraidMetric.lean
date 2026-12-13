import Kpz.Profile.ScatterDoubleBraid

/-!
# A preserved metric for conjugate pairs

Taking the inverse adjoint of a single exchange negates and
conjugates its argument. For conjugate pairs this reverses each
internal order. Moving these reversals through the crossing shows
that the metric is exactly the product of the two internal exchanges.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound Kpz.LaxFamily
open scoped ComplexConjugate

namespace Kpz.Profile.Scatter.Braid

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P Q R : ℂ → Mat ι}
  {a b c e : ℂ}

def Respect (P : ℂ → Mat ι) : Prop :=
  ∀ {z : ℂ}, |z.re| < 1 → (P z)ᴴ * P (-star z) = 1

lemma Respect.pair (h : Respect P) {x y : ℂ} (hx : |x.re| < 1) (he : -star x = y) :
    (P x)ᴴ * P y = 1 := he ▸ h hx

lemma Respect.tail (h : Respect P) {x y : ℂ} (hx : |x.re| < 1) (he : -star x = y)
    (Z : Mat ι) : (P x)ᴴ * (P y * Z) = Z := by
  rw [← Matrix.mul_assoc, h.pair hx he, Matrix.one_mul]

lemma inverse_adjoint (hp : Respect P) (hq : Respect Q) (hr : Respect R)
    (h : Near a b c e)
    (h₁ : -star a = b) (h₂ : -star c = e) :
    (cross P Q R a b c e)ᴴ * cross P Q R b a e c = 1 := by
  have h₃ : -star b = a := by rw [← h₁, star_neg, star_star, neg_neg]
  have h₄ : -star e = c := by rw [← h₂, star_neg, star_star, neg_neg]
  have hs {u v x y : ℂ} (hu : -star u = x) (hv : -star v = y) :
      -star (u-v) = x-y := by rw [star_sub, ← hu, ← hv, neg_sub_neg, neg_sub]
  rw [cross, cross, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
    Matrix.mul_assoc, hq.tail h.ae (hs h₁ h₄), Matrix.mul_assoc, hp.tail h.ac (hs h₁ h₂),
    Matrix.mul_assoc, hr.tail h.be (hs h₃ h₄), hq.pair h.bc (hs h₃ h₂)]

lemma metric (hl : Law P Q) (hr : Law Q R) (hf : ∀ x y, Commute (P x) (R y))
    (hp : Respect P) (hq : Respect Q) (hs : Respect R)
    (h : Near a b c e) (h₁ : -star a = b) (h₂ : -star c = e) :
    (cross P Q R a b c e)ᴴ * reverse P R (c-e) (a-b) * cross P Q R a b c e =
      reverse P R (a-b) (c-e) := by
  rw [Matrix.mul_assoc, reversal hl hr hf h, ← Matrix.mul_assoc,
    inverse_adjoint hp hq hs h h₁ h₂, Matrix.one_mul]

lemma Respect.extend {κ : Type} [Fintype κ] [DecidableEq κ] (h : Respect P)
    (f : Mat ι →ₐ[ℂ] Mat κ) (hf : ∀ A, (f A)ᴴ = f Aᴴ) : Respect (fun t => f (P t)) := by
  intro t ht
  rw [hf, ← map_mul, h ht, map_one]

def upper (u x : ℝ) : ℂ := -Complex.I * (u:ℂ) + x/2
def lower (u x : ℝ) : ℂ := -Complex.I * (u:ℂ) - x/2

lemma upper_lower (u x : ℝ) : upper u x - lower u x = (x:ℂ) := by
  rw [upper, lower]
  ring

lemma neg_star_upper (u x : ℝ) : -star (upper u x) = lower u x := by
  simp only [upper, lower, Complex.star_def, map_add, map_mul, map_neg, Complex.conj_I,
    Complex.conj_ofReal, map_div₀, map_ofNat]
  ring

lemma near {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) (u v : ℝ) :
    Near (upper u x) (lower u x) (upper v y) (lower v y) := by
  rw [abs_lt] at hx hy
  constructor <;> simp [upper, lower, Complex.mul_re, abs_lt] <;> constructor <;> linarith

end Kpz.Profile.Scatter.Braid
