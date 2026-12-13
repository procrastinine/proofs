module

public import Quench.Potts.Marks.Moment

/-!
# A lower bound when the exterior length increases
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.SpinTorus

open Heat
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n m j k : ℕ}
  {l ε : ℝ} {P : Bulk l}

theorem below_power {x : ℝ} (hx : 0 ≤ x) (he : 0 < ε) (he' : ε ≤ 1)
    (hm : n ≤ m) (hb : m ≤ n*k) :
    ε^k * x^n ≤ ε^k * ε + x^m := by
  rcases le_total 1 x with hx' | hx'
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    exact (mul_le_of_le_one_left (pow_nonneg hx n) (pow_le_one₀ he.le he')).trans
      (pow_le_pow_right₀ hx' hm)
  rcases le_total (x^n) ε with h | h
  · exact (mul_le_mul_of_nonneg_left h (pow_nonneg he.le k)).trans
      (le_add_of_nonneg_right (by positivity))
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  refine ((mul_le_of_le_one_right (pow_nonneg he.le k) (pow_le_one₀ hx hx')).trans
      ((pow_le_pow_left₀ he.le h k).trans ?_))
  rw [← pow_mul]
  exact pow_le_pow_of_le_one hx hx' hb

theorem moment_lengthen (D : Calibrated C P) (f : C → ℝ) {p : ℕ} (hp : 0 < p)
    (hj : j ≤ n) (hm : n ≤ m) (hb : m-j ≤ (n-j)*k) (he : 0 < ε) (he' : ε ≤ 1) :
    ε^k * moment P f p n j ≤ ε^k * ε * moment P f p j j + moment P f p m j := by
  let : NeZero p := ⟨hp.ne'⟩
  obtain ⟨S,hs,_⟩ := RowSpectrum.exists_orthonormal C p (Equiv.refl _)
  obtain ⟨w,hw,hw'⟩ := hs.moment_expansion D f j
  rw [hw' _ hj,hw' _ le_rfl,hw' _ (hj.trans hm),Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [Nat.sub_self,pow_zero,mul_one]
  have h := below_power (S.base_nonneg P i) he he' (Nat.sub_le_sub_right hm j) hb
  refine le_trans (le_of_eq (mul_left_comm _ _ _)) ?_
  rw [mul_comm _ (w i), ← mul_add]
  exact mul_le_mul_of_nonneg_left h (hw i)

end Quench.Potts.SpinTorus
end
