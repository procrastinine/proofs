module

public import Quench.Three.Fusion.Tangent

/-!
# An affine relation after five half-steps

Translation by three followed by one inversion expresses the value
of Z on the left in terms of C on the right. Because the identity
is taken before dividing by an eigenvalue, it also controls the
exceptional loci where the usual recurrence degenerates.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Inversion

namespace Level

variable {n : ℕ} (L : Level n) (β : Bulk ell) {t : ℂ}

theorem C_far_edge (h : t.re = 0) :
    L.C β (t+5/2) = parityFactor n * (L.B β (t-1/2) * (scale t)⁻¹ ^ (2*n)) := by
  rw [C, B, show t+5/2+7/2 = t+6 by ring, L.V_six, sub_add_cancel, pow_mul,
    ← P_Q_far β h, div_pow]
  have hp : P β (t-1/2)^n ≠ 0 := pow_ne_zero _ (P_ne β _)
  congr 1
  rw [← mul_div_assoc, div_mul_cancel₀ _ hp]

theorem affine_raw (h₁ : 0 < t.re) (h₂ : t.re ≤ 1/2) :
    L.B β (t-1/2) * L.C β (t+3/2) = parityFactor n * ((1+L.y (t-1)) * scale t ^ (2*n)) := by
  have ht : |(t-1).re| < 1 := by simp [abs_lt]; constructor <;> linarith
  have hd : d (t-1-1) ≠ 0 ∧ d (t-1+1) ≠ 0 := by
    simpa using d_central (show (0:ℝ) < 1 by norm_num) (by norm_num) ht
  have hq : (normW (t-1)-1)^(2*n) ≠ 0 := by
    rw [normW_d_one]
    exact pow_ne_zero _ (neg_ne_zero.mpr (mul_ne_zero hd.1 hd.2))
  have hy := (eq_div_iff hq).mp (L.y_pair_regular ht)
  rw [sub_add_cancel] at hy
  rw [B, C, mul_left_comm, div_mul_div_comm, ← mul_pow, P_Q_right β h₁.le, ← pow_mul,
    sub_add_cancel, show t+3/2+7/2 = t-1+6 by ring, L.V_six, mul_comm (L.V t), ← hy,
    mul_div_assoc, ← div_pow, div_div_eq_mul_div, scale_product]

theorem affine_nonreal (hn : 0 < n) (h₁ : 0 < t.re) (h₂ : t.re ≤ 1/2)
    (h : t.im ≠ 0) :
    L.B β (t-1/2) * L.C β (t+3/2) = L.z (t-1) + parityFactor n * scale t ^ (2*n) := by
  have hs : scale t ≠ 0 := scale_ne (by simpa [strip, abs_of_nonneg h₁.le] using h₂)
    (by intro he; simp [he] at h₁)
  rw [L.affine_raw β h₁ h₂, L.first hn (by simpa using h : (t-1).im ≠ 0),
    ← scale_tan, scale_shift, Even.neg_pow (even_two_mul _), inv_pow,
    add_mul, one_mul, mul_add, mul_comm _ (L.z _), mul_assoc (L.z _),
    mul_assoc (parityFactor n) _ (scale t ^ (2*n)), inv_mul_cancel₀ (pow_ne_zero _ hs),
    mul_one, mul_left_comm _ (L.z _), parityFactor_sq, mul_one, add_comm]

theorem affine (hn : 0 < n) (h₁ : 0 < t.re) (h₂ : t.re ≤ 1/2) :
    L.B β (t-1/2) * L.C β (t+3/2) = L.z (t-1) + parityFactor n * scale t ^ (2*n) := by
  by_cases hi : t.im = 0
  case neg => exact L.affine_nonreal β hn h₁ h₂ hi
  have hb : t-1/2 ∈ strip := by simp [strip, abs_le]; constructor <;> linarith
  have hc : |(t+3/2).re| < 5/2 := by simp [abs_lt]; constructor <;> linarith
  have hz : |(t-1).re| < 2 := by simp [abs_lt]; constructor <;> linarith
  have hs : t ∈ strip := by simpa [strip, abs_of_nonneg h₁.le] using h₂
  have hleft := ((L.B_diff β hb).continuousAt.comp (f := fun z => z-1/2) (by fun_prop)).mul
    ((L.C_diff β hc.le (.inl hc)).continuousAt.comp (f := fun z => z+3/2) (by fun_prop))
  have hright := ((L.z_diff (.inl hz)).continuousAt.comp (f := fun z => z-1) (by fun_prop)).add
    (continuousAt_const (y := parityFactor n) |>.mul ((scale_diff hs).continuousAt.pow (2*n)))
  refine tendsto_nhds_unique ((hleft.tendsto.comp (approach t)).congr' ?_)
    (hright.tendsto.comp (approach t))
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact L.affine_nonreal β hn (t := t+x*Complex.I) (by simpa using h₁)
    (by simpa using h₂) (by simpa [hi] using (show 0 < x from hx).ne')

end Level

end Quench.Potts.Three.Spectral
end
