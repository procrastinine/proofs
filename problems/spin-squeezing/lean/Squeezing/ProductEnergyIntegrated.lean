module

public import Squeezing.ProductEnergyTail

@[expose] public section

/-!
# An integrated probability comparison

An elementary weighted square inequality gives the triangle estimate
on the positive half-line without requiring either tail norm to be
strictly positive.
-/

noncomputable section
namespace Squeezing.ProductEnergy.Moment

open MeasureTheory Set Filter

variable {f g h : ℝ → ℝ} {A B : ℝ}

theorem weighted_bound {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha : 0 < A) (hb : 0 < B) (hu : Real.sqrt x ≤ Real.sqrt y + Real.sqrt z) :
    x ≤ (A+B)/A*y + (A+B)/B*z := by
  have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) hu 2
  rw [Real.sq_sqrt hx] at hh
  apply hh.trans
  have hv := sq_nonneg (B*Real.sqrt y - A*Real.sqrt z)
  field_simp
  linear_combination hv + (A*B+B^2)*Real.sq_sqrt hy + (A*B+A^2)*Real.sq_sqrt hz

theorem integrated_pos (hf : Integrable (weighted f) positiveLine)
    (hg : Integrable (weighted g) positiveLine) (hh : Integrable (weighted h) positiveLine)
    (hp : ∀ t, 0 < t → 0 ≤ f t ∧ 0 ≤ g t ∧ 0 ≤ h t)
    (hu : ∀ t, 0 < t → Real.sqrt (f t) ≤ Real.sqrt (g t) + Real.sqrt (h t))
    (ha : 0 < A) (hb : 0 < B)
    (hg' : ∫ t, weighted g t ∂positiveLine ≤ A^2)
    (hh' : ∫ t, weighted h t ∂positiveLine ≤ B^2) :
    Real.sqrt (∫ t, weighted f t ∂positiveLine) ≤ A+B := by
  have hg₁ := hg.const_mul ((A+B)/A)
  have hh₁ := hh.const_mul ((A+B)/B)
  have ht : ∀ᵐ t ∂positiveLine,
      weighted f t ≤ (A+B)/A * weighted g t + (A+B)/B * weighted h t := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    obtain ⟨hx,hy,hz⟩ := hp t ht
    have hs := weighted_bound hx hy hz ha hb (hu t ht)
    rw [weighted,weighted,weighted,mul_left_comm ((A+B)/A),mul_left_comm ((A+B)/B),
      ←mul_add]
    exact mul_le_mul_of_nonneg_left hs (mul_nonneg (by norm_num) (le_of_lt ht))
  have hm := integral_mono_ae hf (hg₁.add hh₁) ht
  simp only [Pi.add_apply] at hm
  rw [integral_add hg₁ hh₁,integral_const_mul,integral_const_mul] at hm
  apply (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  apply hm.trans
  calc
    _ ≤ (A+B)/A * A^2 + (A+B)/B * B^2 := by gcongr
    _ = _ := by field_simp

theorem integrated (hf : Integrable (weighted f) positiveLine)
    (hg : Integrable (weighted g) positiveLine) (hh : Integrable (weighted h) positiveLine)
    (hp : ∀ t, 0 < t → 0 ≤ f t ∧ 0 ≤ g t ∧ 0 ≤ h t)
    (hu : ∀ t, 0 < t → Real.sqrt (f t) ≤ Real.sqrt (g t) + Real.sqrt (h t))
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hg' : ∫ t, weighted g t ∂positiveLine ≤ A^2)
    (hh' : ∫ t, weighted h t ∂positiveLine ≤ B^2) :
    Real.sqrt (∫ t, weighted f t ∂positiveLine) ≤ A+B := by
  by_contra! hx
  let ε := (Real.sqrt (∫ t, weighted f t ∂positiveLine) - (A+B))/3
  have he : 0 < ε := div_pos (sub_pos.mpr hx) (by norm_num)
  have hv := integrated_pos hf hg hh hp hu (add_pos_of_nonneg_of_pos ha he)
    (add_pos_of_nonneg_of_pos hb he)
    (hg'.trans (pow_le_pow_left₀ ha (le_add_of_nonneg_right he.le) _))
    (hh'.trans (pow_le_pow_left₀ hb (le_add_of_nonneg_right he.le) _))
  unfold ε at hv
  linarith only [hv,hx]

end Squeezing.ProductEnergy.Moment
