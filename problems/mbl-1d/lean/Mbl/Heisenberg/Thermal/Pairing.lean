module

public import Mbl.Heisenberg.Thermal.Gibbs
public import Mbl.Heisenberg.Thermal.Factor

/-!
# Thermal expectations conditioned on positive tests

For a positive test B, form a new density matrix by sandwiching B
between two copies of the Gibbs amplitude P. When B is the identity this
is the original thermal state. The following inequalities also apply
to an amplitude that is not self-adjoint.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Thermal

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {Λ : Finset ℤ} {P A B C : Op Λ} {L : ℝ}

def numerator (P A : Op Λ) : Op Λ →ₗ[ℝ] ℝ where
  toFun B := (trace (A * (P * B * star P))).re
  map_add' X Y := by simp only [mul_add, add_mul, trace_add, Complex.add_re]
  map_smul' r X := by
    simp only [mul_smul_comm, smul_mul_assoc, trace_smul, Complex.smul_re, RingHom.id_apply]

def mass (P : Op Λ) := numerator P 1

def probe (P A B : Op Λ) : ℝ := numerator P A B / mass P B

lemma numerator_eq (P A B : Op Λ) :
    numerator P A B = (trace (A * (P * B * star P))).re := rfl

lemma mass_eq (P B : Op Λ) : mass P B = (trace (P * B * star P)).re := by
  rw [mass,numerator_eq,one_mul]

lemma mass_one (P : Op Λ) : mass P 1 = ‖pack P‖^2 := by
  rw [mass_eq, mul_one, trace_mul_comm, pack_norm_sq]

lemma mass_pos (hP : P ≠ 0) : 0 < mass P 1 := by
  rw [mass_one]
  exact sq_pos_of_pos (norm_pos_iff.mpr (pack.map_ne_zero_iff.mpr hP))

lemma mass_nonneg (P : Op Λ) (hB : 0 ≤ B) : 0 ≤ mass P B := by
  rw [mass_eq]
  exact (Complex.nonneg_iff.mp (Matrix.nonneg_iff_posSemidef.mp
    (star_right_conjugate_nonneg hB P)).trace_nonneg).1

lemma mass_mono (P : Op Λ) (h : B ≤ C) : mass P B ≤ mass P C := by
  rw [← sub_nonneg, ← map_sub]
  exact mass_nonneg _ (sub_nonneg.mpr h)

lemma pack_star (X : Op Λ) : ‖pack (star X)‖ = ‖pack X‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [pack_norm_sq,pack_norm_sq,star_star,trace_mul_comm]

lemma pack_mul_right (X Y : Op Λ) : ‖pack (X*Y)‖ ≤ ‖pack X‖ * ‖Y‖ := by
  rw [← pack_star (X*Y), star_mul,mul_comm]
  simpa only [norm_star,pack_star] using pack_mul_le (star Y) (star X)

lemma numerator_one_bound (P A : Op Λ) :
    |numerator P A 1| ≤ ‖A‖ * mass P 1 := by
  have h := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (pack P) (pack (A*P)))
  rw [pack_inner, ← mul_assoc, ← trace_mul_cycle A P (star P)] at h
  rw [numerator_eq, mul_one, ← mul_assoc, mass_one]
  exact h.trans ((mul_le_mul_of_nonneg_left (pack_mul_le _ _) (norm_nonneg _)).trans_eq (by ring))

lemma numerator_bound (P A : Op Λ) (hB : 0 ≤ B) :
    |numerator P A B| ≤ ‖A‖ * mass P B := by
  obtain ⟨U,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB
  simpa only [numerator_eq,mass_eq,star_mul,star_star,mul_one,mul_assoc] using
    numerator_one_bound (P * star U) A

lemma numerator_norm (P A B : Op Λ) :
    |numerator P A B| ≤ ‖A‖ * ‖B‖ * mass P 1 := by
  have h := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (pack P) (pack (A*(P*B))))
  rw [pack_inner, ← mul_assoc, ← trace_mul_cycle A (P*B) (star P)] at h
  rw [numerator_eq, ← mul_assoc A, mass_one]
  have he := (pack_mul_le A (P*B)).trans
    (mul_le_mul_of_nonneg_left (pack_mul_right _ _) (norm_nonneg _))
  exact h.trans ((mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans_eq (by ring))

lemma mass_norm (P B : Op Λ) : |mass P B| ≤ ‖B‖ * mass P 1 := by
  simpa only [mass,norm_one,one_mul] using numerator_norm P 1 B

lemma probe_bound (P A : Op Λ) (hB : 0 ≤ B) : |probe P A B| ≤ ‖A‖ := by
  by_cases hz : mass P B = 0
  · simp only [probe,hz,div_zero,abs_zero,norm_nonneg]
  have hp := lt_of_le_of_ne (mass_nonneg P hB) (Ne.symm hz)
  rw [probe,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact numerator_bound _ _ hB

lemma numerator_probe (A : Op Λ) (hB : 0 ≤ B) :
    numerator P A B = probe P A B * mass P B := by
  by_cases hz : mass P B = 0
  · have h := numerator_bound P A hB
    rw [hz,mul_zero] at h ⊢
    exact abs_nonpos_iff.mp h
  rw [probe,div_mul_cancel₀ _ hz]

lemma probe_smul (P A B : Op Λ) {a : ℝ} (ha : a ≠ 0) :
    probe P A (a • B) = probe P A B := by
  rw [probe,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_div_mul_left _ _ ha,probe]

lemma probe_distance (P : Op Λ) (hA : ‖A‖ ≤ 1) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    |probe P A B - probe P A C| * mass P B ≤ 2 * ‖B-C‖ * mass P 1 := by
  have hb := numerator_norm P A (B-C)
  have hm := mass_norm P (B-C)
  rw [map_sub] at hb hm
  have hu : |probe P A C| ≤ 1 := (probe_bound P A hC).trans hA
  rw [← abs_of_nonneg (mass_nonneg P hB), ← abs_mul,sub_mul,← numerator_probe A hB]
  rw [show numerator P A B - probe P A C * mass P B =
        (numerator P A B - numerator P A C) - probe P A C * (mass P B - mass P C) by
          rw [numerator_probe A hC]; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have hp := mass_nonneg P (zero_le_one : (0:Op Λ) ≤ 1)
  have ht := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hA (norm_nonneg (B-C))) hp
  linarith only [hb.trans ht, mul_le_mul hu hm (abs_nonneg _) zero_le_one]

end Mbl.Heisenberg.Thermal
