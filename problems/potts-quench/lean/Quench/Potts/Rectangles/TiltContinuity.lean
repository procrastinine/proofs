module

public import Quench.Potts.Rectangles.ObliqueWindow

/-!
# Uniform bounds for powers when the two aspect ratios differ slightly
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real

variable {A R ε x y a : ℝ} {k n : ℕ}

theorem tilt_exp (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ, y ≤ 4*A → |x-y| ≤ δ → |exp x - exp y| ≤ ε := by
  let M := exp (4*A+1)
  have hm : 0 < M := exp_pos _
  have hp : 0 < ε/M := div_pos he hm
  refine ⟨min 1 (ε/M),lt_min one_pos hp,?_⟩
  intro x y hy h
  have hx : x ≤ 4*A+1 := by linarith [(abs_le.mp (h.trans (min_le_left _ _))).2]
  refine (Cubic.exp_difference (exp_le_exp.mpr hx) (exp_le_exp.mpr (by linarith))).trans ?_
  exact (le_div_iff₀ hm).mp (h.trans (min_le_right _ _))

theorem tilt_scalars (ha : 0 < A) (he : 0 < ε) (hR : 0 < R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ a in 𝓝 A,
      ∀ x y : ℝ, -4 ≤ y → y ≤ R+δ → |x+y| ≤ δ →
        |exp (a*x) - exp (-A*y)| ≤ ε := by
  obtain ⟨η,hη,h⟩ := tilt_exp (A := A) he
  let δ := η/(2*A)
  have hd : 0 < δ := by unfold δ;positivity
  have hu : ContinuousAt (fun a : ℝ => |a| * δ + |A-a| * (4+R+δ)) A := by fun_prop
  have hv : |A| * δ + |A-A| * (4+R+δ) < η := by
    rw [abs_of_pos ha,sub_self,abs_zero,zero_mul,add_zero]
    unfold δ
    field_simp
    linarith
  refine ⟨δ,hd,?_⟩
  filter_upwards [hu.eventually (gt_mem_nhds hv)] with a hb
  intro x y hy hy' hx
  have hz : -A*y ≤ 4*A := by nlinarith
  refine h _ _ hz ?_
  have h₁ : |y| ≤ 4+R+δ := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [show a*x - -A*y = a*(x+y)+(A-a)*y by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
    (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))).trans hb.le

theorem tilt_cutoff (ha : 0 < A) (he : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ exp (-(A/2)*R) ≤ ε := by
  have ht : Tendsto (fun R => exp (-(A/2)*R)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id_eq,neg_mul] using
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (half_pos ha))
  exact ((eventually_gt_atTop 0).and (ht.eventually_le_const he)).exists

theorem tilt_tail (ha : 0 < A) (hr : 0 < R) (he : exp (-(A/2)*R) ≤ ε)
    (hk : A/2 ≤ k/(n:ℝ)) (hx : 0 ≤ x) (hx' : x ≤ exp (-R/n)) (hy : R ≤ y) :
    |x^k - exp (-A*y)| ≤ ε := by
  have h₁ : x^k ≤ ε := by
    refine (TraceBound.power_upper hx hx' k).trans ((exp_le_exp.mpr ?_).trans he)
    rw [mul_div_assoc]
    linarith [mul_le_mul_of_nonneg_left hk hr.le]
  have h₂ : exp (-A*y) ≤ ε := (exp_le_exp.mpr
    (by nlinarith : -A*y ≤ -(A/2)*R)).trans he
  exact abs_le.mpr ⟨by linarith [pow_nonneg hx k],by linarith [exp_pos (-A*y)]⟩

end Quench.Potts
end
