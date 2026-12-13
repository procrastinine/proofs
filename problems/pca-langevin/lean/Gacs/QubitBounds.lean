import Gacs.QubitFrame

/-!
# Cost of one insertion and of several at the same site

A single insertion has zero normal component. Thus it costs only
one inverse power of `h`. Two suffice for any number of insertions.
-/

open Finset
noncomputable section
namespace Gacs.Critical

theorem abs_sign (b : Bool) : |sign b| = 1 := by cases b <;> simp [sign]

variable {h : ℝ} (hh : 0 < h) (hs : h ≤ 1) {z : Table} (hz : ∀ a, |z a| ≤ 1)

include hs hh in
theorem tilt_bound : |tilt h| ≤ 1 := by
  unfold tilt
  apply abs_le.mpr
  constructor <;> nlinarith

include hz in
theorem normal_bound : |normal z| ≤ 4 := by
  refine (abs_sub _ _).trans ?_
  have h₁ : |mass z| ≤ 1 := hz _
  have h₂ : |∑ i, corr z i i| ≤ 3 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => hz (some i,some i))).trans ?_)
    simp [Axis]
  linarith

include hh hs hz in
theorem scaled_coord (l : Label) :
    |coord h z l| * h^2 ≤ |normal z| + 36 * h := by
  obtain ⟨i,j,p,q,b⟩ := l
  have hn : |normal z / h^2| * h^2 = |normal z| := by
    rw [abs_div,abs_of_pos (pow_pos hh 2),div_mul_cancel₀ _ (pow_ne_zero _ hh.ne')]
  cases b
  · change |6 * corr z i i - tilt h * (normal z / h^2) + 6 * sign p * out z i| * h^2 ≤ _
    have hc : |6 * corr z i i| ≤ 6 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 6)]
      exact mul_le_of_le_one_right (by norm_num) (hz _)
    have ho : |6 * sign p * out z i| ≤ 6 := by
      rw [abs_mul,abs_mul,abs_sign,mul_one,abs_of_pos (by norm_num : (0:ℝ) < 6)]
      exact mul_le_of_le_one_right (by norm_num) (hz _)
    have ht : |tilt h * (normal z / h^2)| ≤ |normal z / h^2| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (tilt_bound hh hs)
    refine (mul_le_mul_of_nonneg_right
      ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hc ht)) ho))
      (sq_nonneg _)).trans ?_
    nlinarith
  · simp only [coord, ite_true]
    split
    next =>
      have hb : |inp z j - out z j + 2 * sign p * corr z i j| ≤ 4 := by
        have h₁ : |inp z j - out z j| ≤ 1+1 :=
          (abs_sub _ _).trans (add_le_add (hz _) (hz _))
        have h₂ : |2 * sign p * corr z i j| ≤ 2 := by
          rw [abs_mul,abs_mul,abs_sign,mul_one,abs_of_pos (by norm_num : (0:ℝ) < 2)]
          exact mul_le_of_le_one_right (by norm_num) (hz _)
        exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans (by norm_num))
      refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (sq_nonneg h)).trans ?_
      rw [add_mul,hn,abs_mul,abs_div,abs_mul,abs_sign,mul_one,
        abs_of_pos (by norm_num : (0:ℝ) < 9),abs_of_pos hh]
      apply add_le_add le_rfl
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb
        (by positivity : 0 ≤ 9 / h)) (sq_nonneg h)).trans ?_
      field_simp
      norm_num
    next =>
      rw [add_zero,hn]
      linarith

include hh hs hz in
theorem one_cost (hd : normal z = 0) (l : Label) : |coord h z l| ≤ 40 / h := by
  have hb := scaled_coord hh hs hz l
  rw [hd,abs_zero] at hb
  apply (le_div_iff₀ hh).mpr
  apply le_of_mul_le_mul_right _ hh
  nlinarith

include hh hs hz in
theorem two_cost (l : Label) : |coord h z l| ≤ (40 / h)^2 := by
  rw [div_pow, le_div_iff₀ (pow_pos hh _)]
  exact (scaled_coord hh hs hz l).trans (by linarith [normal_bound hz])

end Gacs.Critical
