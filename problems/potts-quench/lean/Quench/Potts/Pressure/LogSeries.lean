module

public import Quench.Potts.Pressure.LogFactor

/-!
# A summable expansion for one pair of reflected zeros
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Factor

open Set

variable {ι : Type*} {w : ℂ} {a : ℝ}

theorem analytic_sum {b : ι → ℝ} (hb : Summable b) {F : ι → ℂ → ℂ}
    (hd : ∀ i z, z ∈ region → DifferentiableAt ℂ (F i) z)
    (he : ∀ i z, z ∈ region → ‖F i z‖ ≤ b i * ‖z‖) (hw : w ∈ region) :
    AnalyticAt ℂ (fun z => ∑' i, F i z) w := by
  let U := region ∩ {z : ℂ | ‖z‖ < ‖w‖ + 1}
  have ho : IsOpen U := region_open.inter (isOpen_lt continuous_norm continuous_const)
  have hw' : w ∈ U := ⟨hw,by simp⟩
  refine (Complex.differentiableOn_tsum_of_summable_norm (F := F) (U := U)
    (hb.mul_right (‖w‖+1)) (fun i z hz => (hd i z hz.1).differentiableWithinAt)
    ho ?_).analyticAt (ho.mem_nhds hw')
  intro i z hz
  have h : 0 ≤ b i := by
    have hb' := (norm_nonneg _).trans (he i 1 (by simp [region]))
    simpa using hb'
  exact (he i z hz.1).trans (mul_le_mul_of_nonneg_left (le_of_lt hz.2) h)

def pole (a : ℝ) (k : ℕ) := a+2*k

def block (a : ℝ) (k : ℕ) (w : ℂ) :=
  2 * (term (pole a k) w - term (pole a k+1) w)

def potential (a : ℝ) (w : ℂ) := ∑' k, block a k w

def mass (a : ℝ) (k : ℕ) := 4 * (coeff (pole a k) - coeff (pole a (k+1)))

theorem pole_one (ha : 1 ≤ a) (k : ℕ) : 1 ≤ pole a k := by
  unfold pole
  linarith [Nat.cast_nonneg (α := ℝ) k]

@[simp] theorem pole_zero (a : ℝ) : pole a 0 = a := by simp [pole]

theorem pole_succ (a : ℝ) (k : ℕ) : pole a (k+1) = pole a k+2 := by
  unfold pole
  push_cast
  ring

theorem block_diff (ha : 1 ≤ a) (k : ℕ) (hw : w ∈ region) :
    DifferentiableAt ℂ (block a k) w :=
  ((term_diff (pole_one ha k) hw).sub
    (term_diff (show 1 ≤ pole a k+1 by linarith [pole_one ha k]) hw)).const_mul _

theorem mass_nonneg (ha : 1 ≤ a) (k : ℕ) : 0 ≤ mass a k :=
  mul_nonneg (by norm_num) (sub_nonneg.mpr (coeff_le (pole_one ha k)
    (by rw [pole_succ]; linarith)))

theorem mass_sum_le (ha : 1 ≤ a) (n : ℕ) : ∑ k ∈ range n, mass a k ≤ 4 * coeff a := by
  unfold mass
  rw [← mul_sum, sum_range_sub' (fun k => coeff (pole a k)), pole_zero]
  linarith [coeff_pos (pole_one ha n)]

theorem mass_summable (ha : 1 ≤ a) : Summable (mass a) :=
  summable_of_sum_range_le (mass_nonneg ha) (mass_sum_le ha)

theorem block_le (ha : 1 ≤ a) (k : ℕ) (hw : w ∈ region) :
    ‖block a k w‖ ≤ mass a k * ‖w‖ := by
  have hd := pole_one ha k
  have h := term_dist hd (d := pole a k+1) (by linarith) hw
  have he := coeff_le (a := pole a k+1) (d := pole a (k+1)) (by linarith)
    (by rw [pole_succ];linarith)
  rw [block,norm_mul, show ‖(2:ℂ)‖ = 2 by simp,mass]
  linarith [mul_le_mul_of_nonneg_right he (norm_nonneg w)]

theorem block_summable (ha : 1 ≤ a) (hw : w ∈ region) :
    Summable (fun k => block a k w) :=
  Summable.of_norm_bounded ((mass_summable ha).mul_right ‖w‖) (fun k => block_le ha k hw)

theorem potential_analytic (ha : 1 ≤ a) (hw : w ∈ region) :
    AnalyticAt ℂ (potential a) w :=
  analytic_sum (mass_summable ha) (fun k _ h => block_diff ha k h)
    (fun k _ h => block_le ha k h) hw

theorem potential_le (ha : 1 ≤ a) (hw : w ∈ region) :
    ‖potential a w‖ ≤ 4 * coeff a * ‖w‖ := by
  refine le_of_tendsto ((block_summable ha hw).hasSum.tendsto_sum_nat.norm)
    (Eventually.of_forall fun n => ?_)
  exact (norm_sum_le _ _).trans ((sum_le_sum fun i _ => block_le ha i hw).trans
    (by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (mass_sum_le ha n) (norm_nonneg _)))

theorem potential_star (ha : 1 ≤ a) (hw : w ∈ region) :
    potential a (star w) = star (potential a w) := by
  rw [potential,potential,tsum_star]
  refine tsum_congr fun k => ?_
  have hd := pole_one ha k
  rw [block,block, term_star hd hw, term_star (show 1 ≤ pole a k+1 by linarith) hw]
  simp

@[simp] theorem potential_zero (a : ℝ) : potential a 0 = 0 := by simp [potential,block]

end Quench.Potts.Factor
end
