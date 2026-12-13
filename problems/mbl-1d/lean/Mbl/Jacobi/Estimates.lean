module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Two moments from the ends of an interval

For a tridiagonal resolvent the two endpoints give two equations with the
same second moment. Their difference determines the first moment. Recovering
both therefore costs a single factor given by the inverse field difference.
These scalar estimates also keep track of the boundary terms passed to the
next interval.
-/

@[expose] public section
noncomputable section

namespace Mbl.Jacobi

/-- Cost of one step of the recursion, before the small divisor. -/
def stepCost (M : ℝ) := 40 * M ^ 3

lemma one_le_stepCost {M : ℝ} (hM : 1 ≤ M) : 1 ≤ stepCost M := by
  unfold stepCost
  linarith [show 1 ≤ M ^ 3 from one_le_pow₀ hM]

variable {M R m : ℝ}

private lemma mul_bounded {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) :
    |x * y| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private lemma sq_mul_bounded {x y : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ R) :
    |x ^ 2 * y| ≤ M ^ 2 * R := by
  apply mul_bounded _ hy
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hx _

private lemma diff_bounded {x y z A B C : ℝ}
    (hx : |x| ≤ A) (hy : |y| ≤ B) (hz : |z| ≤ C) :
    |x - y - z| ≤ A + B + C :=
  (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hx hy)) hz)

private lemma scale_bounded (hm : |m| ≤ 1) {x A : ℝ} (hx : |x| ≤ A) :
    |m * x| ≤ A := (mul_bounded hm hx).trans_eq (one_mul _)

private lemma grow (hM : 1 ≤ M) (hR : 0 ≤ R) {k l : ℕ} (h : k ≤ l) :
    M ^ k * R ≤ M ^ l * R := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM h) hR

/-- Each squared recurrence bounds one combination of the two moments.
The other inputs are the zeroth moments and two boundary terms from a
strictly larger interval. -/
lemma square_estimate (hM : 1 ≤ M) (hR : 0 ≤ R)
    {x p q r a b c d u v : ℝ} (hx : |x| ≤ M) (ha : |a| ≤ M) (hb : |b| ≤ M)
    (hr : |r| ≤ R) (hc : |c| ≤ R) (hd : |d| ≤ R) (hu : |u| ≤ R) (hv : |v| ≤ R)
    (he : q - 2 * x * p + x ^ 2 * r =
      a ^ 2 * c + 2 * (v - x * u) - b ^ 2 * d) :
    |q - 2 * x * p| ≤ 7 * M ^ 2 * R := by
  have h1 : M * R ≤ M ^ 2 * R := by simpa using grow hM hR (show 1 ≤ 2 by decide)
  have h2 : R ≤ M ^ 2 * R := by simpa using grow hM hR (show 0 ≤ 2 by decide)
  have hs := (abs_sub v (x * u)).trans (add_le_add hv (mul_bounded hx hu))
  have hc' := abs_le.mp (sq_mul_bounded ha hc)
  have hd' := abs_le.mp (sq_mul_bounded hb hd)
  have hr' := abs_le.mp (sq_mul_bounded hx hr)
  rw [abs_le] at hs ⊢
  constructor <;> linarith

/-- Both positive moments cost only one small divisor m, even when both
are used in the subsequent recursions. -/
theorem recover_moments (hM : 1 ≤ M) (hR : 0 ≤ R)
    {x y p q : ℝ} (hx : |x| ≤ M) (hm : |m| ≤ 1) (hxy : |m| ≤ |x - y|)
    (hp : |q - 2 * x * p| ≤ 7 * M ^ 2 * R)
    (hq : |q - 2 * y * p| ≤ 7 * M ^ 2 * R) :
    |m * p| ≤ 7 * M ^ 2 * R ∧ |m * q| ≤ 21 * M ^ 3 * R := by
  have hp' : |m * p| ≤ 7 * M ^ 2 * R := by
    have h := (abs_sub _ _).trans (add_le_add hq hp)
    rw [show q - 2 * y * p - (q - 2 * x * p) = 2 * ((x - y) * p) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul] at h
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hxy (abs_nonneg _)).trans (by linarith)
  refine ⟨hp', ?_⟩
  have h := abs_le.mp (scale_bounded hm hp)
  have h' := abs_le.mp (mul_bounded hx hp')
  have hg := grow hM hR (show 2 ≤ 3 by decide)
  rw [abs_le]
  constructor <;> linarith

/-- The two boundary terms for one end use the two recovered moments. -/
lemma boundary_estimate (hM : 1 ≤ M) (hR : 0 ≤ R)
    {x p q r u v : ℝ} (hx : |x| ≤ M) (hm : |m| ≤ 1)
    (hr : |r| ≤ R) (hu : |u| ≤ R) (hv : |v| ≤ R)
    (hp : |m * p| ≤ 7 * M ^ 2 * R) (hq : |m * q| ≤ 21 * M ^ 3 * R) :
    |m * (p - x * r - u)| ≤ 9 * M ^ 2 * R ∧
    |m * (q - x * p - v)| ≤ 29 * M ^ 3 * R := by
  constructor
  · rw [mul_sub, mul_sub, mul_left_comm m x]
    refine (diff_bounded hp (mul_bounded hx (scale_bounded hm hr))
      (scale_bounded hm hu)).trans ?_
    have h1 : M * R ≤ M ^ 2 * R := by simpa using grow hM hR (show 1 ≤ 2 by decide)
    have h2 : R ≤ M ^ 2 * R := by simpa using grow hM hR (show 0 ≤ 2 by decide)
    linarith
  · rw [mul_sub, mul_sub, mul_left_comm m x]
    refine (diff_bounded hq (mul_bounded hx hp) (scale_bounded hm hv)).trans ?_
    have h3 : R ≤ M ^ 3 * R := by simpa using grow hM hR (show 0 ≤ 3 by decide)
    linarith

/-- One further recursion either passes a boundary term to the next
interval or recovers the nearest-neighbor entry. -/
lemma edge_estimate (hM : 1 ≤ M) (hR : 0 ≤ R)
    {y t u v w r : ℝ} (hy : |y| ≤ M) (ht : |t| ≤ M) (hm : |m| ≤ 1)
    (hw : |w| ≤ R) (hr : |r| ≤ R)
    (hu : |m * u| ≤ 9 * M ^ 2 * R) (hv : |m * v| ≤ 29 * M ^ 3 * R) :
    |m * (v - y * u - w - t ^ 2 * r)| ≤ stepCost M * R := by
  rw [mul_sub, mul_sub, mul_sub, mul_left_comm m y, mul_left_comm m (t ^ 2)]
  refine (abs_sub _ _).trans ((add_le_add
    (diff_bounded hv (mul_bounded hy hu) (scale_bounded hm hw))
    (sq_mul_bounded ht (scale_bounded hm hr))).trans ?_)
  have h3 : R ≤ M ^ 3 * R := by simpa using grow hM hR (show 0 ≤ 3 by decide)
  unfold stepCost
  linarith [grow hM hR (show 2 ≤ 3 by decide)]

/-- The same cost controls all four boundary estimates. -/
lemma subordinate (hM : 1 ≤ M) (hR : 0 ≤ R) :
    9 * M ^ 2 * R ≤ stepCost M * R ∧ 29 * M ^ 3 * R ≤ stepCost M * R := by
  unfold stepCost
  have h : 0 ≤ M ^ 3 * R := mul_nonneg (pow_nonneg (by linarith) _) hR
  constructor <;> linarith [grow hM hR (show 2 ≤ 3 by decide)]

end Mbl.Jacobi
