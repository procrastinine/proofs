module

public import Quench.Three.Fusion.QShift

/-!
# Finite-ring normalized transfers

The two eigenvalues B and C share the entire row, with a shift by
three. Their products give the three eigenvalues Y, Z and W. The
relations remain valid at zeros of the numerators.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Inversion

namespace Level

variable {n : ℕ} (L : Level n) (β : Bulk ell) {t : ℂ}

def B (t : ℂ) := L.V (t+1/2) / P β t ^ n
def C (t : ℂ) := parityFactor n * (L.V (t+7/2) / Q β t ^ n)

theorem B_diff (h : t ∈ strip) : DifferentiableAt ℂ (L.B β) t :=
  ((L.V_diff _).comp t (f := fun z => z+1/2) (by fun_prop)).div
    ((P_analytic β h).differentiableAt.pow _) (pow_ne_zero _ (P_ne β _))

theorem C_diff (h : |t.re| ≤ 5/2) (hn : |t.re| < 5/2 ∨ t.im ≠ 0) :
    DifferentiableAt ℂ (L.C β) t :=
  DifferentiableAt.const_mul (((L.V_diff _).comp t (f := fun z => z+7/2) (by fun_prop)).div
    ((Q_diff β h).pow _) (pow_ne_zero _ (Q_ne β h hn))) _

theorem B_mirror (h : t ∈ strip) : L.B β (-star t) = star (L.B β t) := by
  rw [B, B, P_mirror β h, star_div₀, star_pow, ← L.V_reflect, star_add, star_div₀,
    star_one, star_ofNat, show 1-(star t+1/2) = -star t+1/2 by ring]

theorem C_mirror (t : ℂ) : L.C β (-star t) = star (L.C β t) := by
  rw [C, C, Q_mirror, star_mul', parityFactor_star, star_div₀, star_pow, ← L.V_reflect, ← L.V_six (1-star (t+7/2)),
    star_add, star_div₀, star_ofNat, star_ofNat, show 1-(star t+7/2)+6 = -star t+7/2 by ring]

theorem BC (h : t ∈ strip) : L.B β t * L.C β t = L.w t := by
  rw [B, C, mul_left_comm, div_mul_div_comm, ← mul_pow, Q_central β h, mul_div_cancel₀ _ (P_ne β _),
    ← pow_mul, L.w_pair]

theorem y_pair_regular (h : |t.re| < 1) :
    1 + L.y t = L.V t * L.V (t+1) / (normW t - 1)^(2*n) := by
  have hd : d (t-1) ≠ 0 ∧ d (t+1) ≠ 0 := by
    simpa using d_central (show (0:ℝ) < 1 by norm_num) (by norm_num) h
  rw [L.y_regular hd.1 hd.2, f_pair, normW_one, add_sub_cancel]

theorem z_pair_regular (h : |t.re| < 2) :
    1 + L.z t = L.V (t+3) * L.V (t+4) / (normW t + 1)^(2*n) := by
  have hd := d_shifted h
  change 1 + L.y (t+3) = _
  rw [L.y_regular hd.1 hd.2, f_pair, normW_one, add_sub_cancel, normW_step,
    show t+3+1 = t+4 by ring, show -normW t - 1 = -(normW t + 1) by ring,
    Even.neg_pow (even_two_mul _)]

theorem B_shift (h : t.re = 0) : L.B β (t-1/2) * L.B β (t+1/2) = 1 + L.y t := by
  rw [B, B, div_mul_div_comm, ← mul_pow, P_shift β h, ← pow_mul, sub_add_cancel,
    show t+1/2+1/2 = t+1 by ring, L.y_pair_regular (by simp [h])]

theorem C_shift (h : |t.re| < 2) : L.C β (t-1/2) * L.C β (t+1/2) = 1 + L.z t := by
  rw [C, C, mul_mul_mul_comm, parityFactor_sq, one_mul, div_mul_div_comm, ← mul_pow, Q_shift β h, ← pow_mul,
    show t-1/2+7/2 = t+3 by ring, show t+1/2+7/2 = t+4 by ring, L.z_pair_regular h]

theorem B_reduced (t : ℂ) :
    L.B β t = L.phase * L.reduced β (t+1/2) * Complex.exp (correction Colour n (t+1/2)) := by
  rw [B, L.V_entire, P, RowLine.reduced, ← Complex.exp_nat_mul, div_eq_mul_inv, ← Complex.exp_neg,
    mul_assoc L.phase, mul_assoc L.phase, mul_assoc (L.entireValue _ _), ← Complex.exp_add,
    sub_add_cancel, neg_mul]

theorem phase_norm : ‖L.phase‖ = 1 := by
  rw [phase, Complex.norm_exp]
  simp

theorem reduced_le_B (h : t ∈ strip) : ‖L.reduced β (t+1/2)‖ ≤ ‖L.B β t‖ := by
  rw [L.B_reduced, norm_mul, norm_mul, L.phase_norm, one_mul, Complex.norm_exp]
  exact le_mul_of_one_le_right (norm_nonneg _)
    (Real.one_le_exp_iff.mpr (correction_re Colour _ (central_band h)))

end Level

end Quench.Potts.Three.Spectral
end
