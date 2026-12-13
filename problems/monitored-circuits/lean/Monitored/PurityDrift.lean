module

public import Monitored.Purity

/-!
# A signed correction to the drift of a function of purity
-/

@[expose] public section
noncomputable section

open Finset Matrix
open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate

namespace Monitored.Purity

def score (p : ℝ) := p^2 + 32*p

def born (x : ℝ) (f : ℝ → ℝ) := (1+x)/2*f 1 + (1-x)/2*f (-1)

def quadratic (x y q : ℝ) :=
  4*y^2/(1-x^2)-8*x*y*q/(1-x^2)^2+(1+3*x^2)*q^2/(1-x^2)^3

def correction (x q : ℝ) := x^2*q/(1-x^2) + q^2/(1-x^2)^3

theorem sign_mean (x y q : ℝ) (h : 1-x^2 ≠ 0) :
    born x (change x y q) = q/(1-x^2) := by
  have hm : 1-x ≠ 0 := by intro he; apply h; nlinarith
  have hp : 1+x ≠ 0 := by intro he; apply h; nlinarith
  simp only [born, change, one_mul, neg_one_mul, ← sub_eq_add_neg]
  rw [show 1-x^2 = (1-x)*(1+x) by ring]
  field_simp
  ring

theorem sign_second (x y q : ℝ) (h : 1-x^2 ≠ 0) :
    born x (fun t => change x y q t ^ 2) = quadratic x y q := by
  have hm : 1-x ≠ 0 := by intro he; apply h; nlinarith
  have hp : 1+x ≠ 0 := by intro he; apply h; nlinarith
  simp only [born, change, quadratic, one_mul, neg_one_mul, ← sub_eq_add_neg]
  rw [show 1-x^2 = (1-x)*(1+x) by ring]
  field_simp
  ring

theorem cross_bounds (x y q r : ℝ) (hr : 0 ≤ r) :
    -(32*x^2*y^2/r + q^2/(2*r^3)) ≤ 8*x*y*q/r^2 ∧
      8*x*y*q/r^2 ≤ 32*x^2*y^2/r + q^2/(2*r^3) := by
  rcases hr.eq_or_lt with hr|hr
  · simp [← hr]
  constructor <;> field_simp
  · linarith [sq_nonneg (8*x*y*r+q)]
  · linarith [sq_nonneg (8*x*y*r-q)]

theorem drift_inequality (p x y q : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hy : y^2 ≤ q) (hx : 0 < 1-x^2) :
    correction x q / 2 ≤
      (2*p+32)*q/(1-x^2)+quadratic x y q-((2*p+32)*q+4*y^2) ∧
      (2*p+32)*q/(1-x^2)+quadratic x y q-((2*p+32)*q+4*y^2) ≤
        70*correction x q := by
  let u := x^2*q/(1-x^2)
  let v := x^2*y^2/(1-x^2)
  let w := q^2/(1-x^2)^3
  have hq := (sq_nonneg y).trans hy
  have hu : 0 ≤ u := by unfold u; positivity
  have hw : 0 ≤ w := by unfold w; positivity
  have hv : v ≤ u := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hy (sq_nonneg x)) hx.le
  have he :
      (2*p+32)*q/(1-x^2)+quadratic x y q-((2*p+32)*q+4*y^2) =
      (2*p+32)*u+4*v-8*x*y*q/(1-x^2)^2+(1+3*x^2)*w := by
    unfold u v w quadratic
    field_simp
    ring
  have hh : -(32*v + w/2) ≤ 8*x*y*q/(1-x^2)^2 ∧
      8*x*y*q/(1-x^2)^2 ≤ 32*v + w/2 := by
    convert cross_bounds x y q (1-x^2) hx.le using 2 <;> unfold v w <;> field_simp
  rw [he, show correction x q = u+w from rfl]
  constructor
  · linarith [hh.2, mul_nonneg hp hu, mul_nonneg (sq_nonneg x) hw]
  · linarith [hh.1, mul_le_mul_of_nonneg_right hp' hu, mul_nonneg hx.le hw]

theorem correction_bounds (x q : ℝ) (hx : 0 ≤ 1-x^2) (hq : 0 ≤ q)
    (hq' : q ≤ 4*(1-x^2)^2) :
    q^2 ≤ correction x q ∧ correction x q ≤ 4*q+20*x^2 := by
  unfold correction
  rcases hx.eq_or_lt with he|he
  · rw [← he] at hq' ⊢
    have : q = 0 := by linarith
    simp [this, sq_nonneg]
  have h1 : q^2 ≤ q^2/(1-x^2)^3 :=
    le_div_self (sq_nonneg q) (by positivity)
      (pow_le_one₀ he.le (by linarith [sq_nonneg x]))
  have h2 : x^2*q/(1-x^2) ≤ 4*x^2 := by
    rw [div_le_iff₀ he]
    have hh : q ≤ 4*(1-x^2) := by nlinarith [mul_nonneg he.le (sq_nonneg x)]
    linarith [mul_le_mul_of_nonneg_right hh (sq_nonneg x)]
  have h3 : q^2/(1-x^2)^3 ≤ 4*q/(1-x^2) := by
    field_simp
    linarith [mul_le_mul_of_nonneg_left hq' hq]
  have h4 : 4*q/(1-x^2) = 4*q + 4*(x^2*q/(1-x^2)) := by field_simp; ring
  exact ⟨h1.trans (le_add_of_nonneg_left (by positivity)), by linarith⟩

variable {I : Type} [Fintype I] [LinearOrder I] {R A : Matrix I I ℂ}

def gain (R A : Matrix I I ℂ) (f : ℝ → ℝ) :=
  born (bias A) fun t => f (mass (post R A t)) - f (mass R)

def remainder (R A : Matrix I I ℂ) :=
  gain R A score - ((2*mass R+32)*q R A+4*y R A^2)

namespace Split

variable (S : Split R A)
include S

omit [LinearOrder I] in
theorem gain_formula (f : ℝ → ℝ) :
    gain R A f = born (bias A)
      (fun t => f (mass R + change (bias A) (y R A) (q R A) t)-f (mass R)) := by
  have he (t : ℝ) : (1+t*bias A)/2*(f (mass (post R A t))-f (mass R)) =
      (1+t*bias A)/2*(f (mass R+change (bias A) (y R A) (q R A) t)-f (mass R)) := by
    by_cases ht : 1 + t*bias A = 0
    · simp [ht]
    rw [S.post_change _ ht]
  unfold gain born
  simpa only [one_mul, neg_one_mul, ← sub_eq_add_neg] using congrArg₂ (·+·) (he 1) (he (-1))

theorem purity_gain : gain R A id = q R A / r A := by
  rw [S.gain_formula]
  simp only [id, add_sub_cancel_left]
  by_cases h : r A = 0
  · obtain ⟨hq,hy⟩ := S.endpoint h
    simp [hq, hy, born, change]
  exact sign_mean _ _ _ h

theorem gain_ge : q R A ≤ gain R A id := by
  rw [S.purity_gain]
  by_cases h : r A = 0
  · simp [(S.endpoint h).1]
  exact le_div_self (mass_nonneg _) (lt_of_le_of_ne S.r_nonneg (Ne.symm h)) r_le

omit [LinearOrder I] in
theorem score_formula :
    gain R A score = (2*mass R+32) * born (bias A) (change (bias A) (y R A) (q R A)) +
      born (bias A) (fun t => change (bias A) (y R A) (q R A) t ^ 2) := by
  rw [S.gain_formula]
  unfold born score
  ring

theorem defect :
    correction (bias A) (q R A) / 2 ≤ remainder R A ∧
    remainder R A ≤ 70 * correction (bias A) (q R A) := by
  by_cases h : r A = 0
  · obtain ⟨hq,hy⟩ := S.endpoint h
    simp [remainder, S.score_formula, born, change, hq, hy, correction]
  have he : 1 - bias A ^ 2 ≠ 0 := h
  rw [remainder, S.score_formula, sign_mean _ _ _ he, sign_second _ _ _ he, ← mul_div_assoc]
  exact drift_inequality _ _ _ _ (mass_nonneg _) S.purity_le S.y_le
    (lt_of_le_of_ne S.r_nonneg (Ne.symm h))

theorem bounded :
    q R A ^ 2 / 2 ≤ remainder R A ∧ remainder R A ≤ 280*q R A+1400*bias A^2 := by
  have hc := correction_bounds (bias A) (q R A) S.r_nonneg (mass_nonneg _) S.q_le
  constructor <;> linarith [S.defect.1, S.defect.2, hc.1, hc.2]

end Split

end Monitored.Purity
