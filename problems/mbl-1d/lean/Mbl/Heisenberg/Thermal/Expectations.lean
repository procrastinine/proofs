module

public import Mbl.Heisenberg.Thermal.Endpoints
public import Mbl.Heisenberg.Thermal.Overlap

/-!
# Connected thermal expectations

The Gibbs expectation is stationary. Consequently, subtracting the mean
from both factors in a time correlation has the same effect as subtracting
the square of the mean from the uncentered correlation.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Thermal

open Matrix NormedSpace Mbl.Memory
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {Λ Γ : Finset ℤ} {G X : Op Λ}

lemma partition_ne (hG : IsSelfAdjoint G) (β : ℝ) : trace (exp ((-β) • G)) ≠ 0 := by
  let : NormedAlgebra ℚ (Op Λ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have h : weight G β ≠ 0 := (NormedSpace.isUnit_exp _).ne_zero
  rw [partition hG,← mass_one]
  exact Complex.ofReal_ne_zero.mpr (mass_pos h).ne'

lemma gibbs_one (hG : IsSelfAdjoint G) (β : ℝ) : gibbs G β 1 = 1 := by
  rw [gibbs,mul_one,div_self (partition_ne hG β)]

lemma gibbs_add (G : Op Λ) (β : ℝ) (X Y : Op Λ) :
    gibbs G β (X+Y) = gibbs G β X + gibbs G β Y := by
  rw [gibbs,mul_add,trace_add,add_div,gibbs,gibbs]

lemma gibbs_sub (G : Op Λ) (β : ℝ) (X Y : Op Λ) :
    gibbs G β (X-Y) = gibbs G β X - gibbs G β Y := by
  rw [gibbs,mul_sub,trace_sub,sub_div,gibbs,gibbs]

lemma gibbs_smul (G : Op Λ) (β : ℝ) (z : ℂ) (X : Op Λ) :
    gibbs G β (z • X) = z * gibbs G β X := by
  rw [gibbs,mul_smul_comm,trace_smul,smul_eq_mul,mul_div_assoc,gibbs]

lemma gibbs_smul_real (G : Op Λ) (β c : ℝ) (X : Op Λ) :
    gibbs G β (c • X) = c • gibbs G β X := by
  rw [← Complex.coe_smul,gibbs_smul,Complex.real_smul]

lemma gibbs_real (hG : IsSelfAdjoint G) (β : ℝ) (hX : IsSelfAdjoint X) :
    ((gibbs G β X).re : ℂ) = gibbs G β X := by
  have h : IsSelfAdjoint (exp ((-β) • G)) := by
    rw [← weight_sq,isSelfAdjoint_iff,star_mul,(weight_selfAdjoint hG β).star_eq]
  rw [← Complex.conj_eq_iff_re,gibbs,partition hG,map_div₀,Complex.conj_ofReal,
    starRingEnd_apply,← trace_conjTranspose,← star_eq_conjTranspose,
    star_mul,h.star_eq,hX.star_eq,trace_mul_comm]

lemma gibbs_re_diff (hG : IsSelfAdjoint G) (β : ℝ) (A B : Op Λ) :
    |(gibbs G β A).re - (gibbs G β B).re| ≤ ‖A-B‖ := by
  rw [← Complex.sub_re,← gibbs_sub]
  exact (Complex.abs_re_le_norm _).trans (gibbs_norm_le hG β _)

lemma gibbs_orbit (hG : IsSelfAdjoint G) (β : ℝ) (X : Op Λ) (t : ℝ) :
    gibbs G β (orbit G X t) = gibbs G β X := by
  have hc : Commute G (exp ((-β) • G)) := ((Commute.refl G).smul_right _).exp_right
  have h := orbit_mul hG (exp ((-β) • G)) X t
  rw [orbit_eq_of_commute hG hc] at h
  rw [gibbs,gibbs,← h,orbit,mixedOrbit,trace_mul_cycle,(propagator_unitary hG t).1,one_mul]

lemma correlation_expand (hG : IsSelfAdjoint G) (β : ℝ) (X : Op Λ) (t : ℝ) :
    correlation G β X t =
      (gibbs G β (X * orbit G X t)).re - (gibbs G β X).re^2 := by
  unfold correlation centered
  dsimp only
  rw [orbit_sub,orbit_eq_of_commute hG ((Commute.one_right _).smul_right _),
    sub_mul,mul_sub,mul_sub,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,
    mul_one,one_mul,one_mul,gibbs_sub,gibbs_sub,gibbs_sub,gibbs_smul_real,
    gibbs_smul_real,gibbs_smul_real,gibbs_smul_real,gibbs_one hG,gibbs_orbit hG]
  simp only [Complex.sub_re,Complex.smul_re,Complex.one_re,smul_eq_mul]
  ring

theorem response_expand (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (β : ℝ) (A : Op Λ) :
    (response Λ W ω β A).re =
      (gibbs (H Λ W ω) β (A * Z Λ 0)).re -
        (gibbs (H Λ W ω) β (Z Λ 0)).re * (gibbs (H Λ W ω) β A).re := by
  change (gibbs _ _ (A * centered _ _ _)).re = _
  rw [centered,mul_sub,mul_smul_comm,mul_one,gibbs_sub,gibbs_smul_real,
    Complex.sub_re,Complex.smul_re,smul_eq_mul]

end Mbl.Heisenberg.Thermal
