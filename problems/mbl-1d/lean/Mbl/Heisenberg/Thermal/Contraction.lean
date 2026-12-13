module

public import Mbl.Heisenberg.Thermal.Order

/-!
# A common term in two conditioned thermal expectations

When an approximate relative factor U is disjoint from a positive
test B, conjugation changes it by bounded factors in operator order.
One may subtract a multiple of B and retain a positive remainder.
The multiple is chosen so that B receives the same weight for every test.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Thermal

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {Λ : Finset ℤ} {P A B U V : Op Λ} {L M : ℝ} {S : Finset ℤ}

def expansion (M : ℝ) := 2 * M^4
def fraction (M : ℝ) := (expansion M)⁻¹

theorem expansion_one (hM : 1 ≤ M) : 1 ≤ expansion M := by
  unfold expansion
  linarith [one_le_pow₀ hM (n := 4)]

theorem fraction_pos (hM : 1 ≤ M) : 0 < fraction M :=
  inv_pos.mpr (zero_lt_one.trans_le (expansion_one hM))

theorem fraction_lt (hM : 1 ≤ M) : fraction M < 1 := by
  have he : 1 < 2 * M^4 := by linarith [one_le_pow₀ hM (n := 4)]
  exact inv_lt_one_of_one_lt₀ he

private lemma remainder {u : ℝ} (h : Test L B)
    (hU : InvertibleBound M U) (hM : 1 ≤ M) (hc : Commute U B)
    (hu : 0 ≤ u) (hu' : u ≤ (M^2)⁻¹ / 2) :
    Test (expansion M * L) ((2 * M^2) • (U*B*star U - u • B)) := by
  have hm := zero_lt_one.trans_le hM
  have hi := h.conj hU hM hc
  have h₁ : (1 : Op Λ) ≤ (2 * M^2) • (U*B*star U - u • B) := by
    have hc' : ((M^2)⁻¹/2) • B ≤ U*B*star U - u • B := by
      rw [le_sub_iff_add_le,← add_smul]
      exact (smul_le_smul_of_nonneg_right (by linarith : (M^2)⁻¹/2 + u ≤ (M^2)⁻¹)
        h.nonneg).trans hi.1
    have he := smul_le_smul_of_nonneg_left hc' (by positivity : 0 ≤ 2*M^2)
    rw [smul_smul,show 2 * M^2 * ((M^2)⁻¹/2) = 1 by field_simp, one_smul] at he
    exact h.lower.trans he
  have h₂ := smul_le_smul_of_nonneg_left
    ((sub_le_self _ (smul_nonneg hu h.nonneg)).trans hi.2)
    (by positivity : 0 ≤ 2*M^2)
  refine ⟨h₁,(CStarAlgebra.norm_le_norm_of_le_of_nonneg h₂ (zero_le_one.trans h₁)).trans ?_⟩
  rw [smul_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    show 2*M^2*M^2 = expansion M by unfold expansion; ring]
  exact mul_le_mul_of_nonneg_left h.norm (zero_le_one.trans (expansion_one hM))

theorem Test.contract (h : Test L B)
    (hU : InvertibleBound M U) (hM : 1 ≤ M) (hc : Commute U B)
    (hs : Supported S B) (hu : Supported S U)
    (hP : P ≠ 0) (A : Op Λ) :
    ∃ Y : Op Λ, Test (expansion M * L) Y ∧ Supported S Y ∧
      probe P A (U*B*star U) =
        fraction M * probe P A B + (1-fraction M) * probe P A Y := by
  let Q := U*B*star U
  let u := fraction M * mass P Q / mass P B
  have hm := zero_lt_one.trans_le hM
  have hp := h.mass_pos hP
  have hQ : 0 ≤ Q := star_right_conjugate_nonneg h.nonneg U
  have hq : 0 < mass P Q := by
    have he := mass_mono P (h.conj hU hM hc).1
    rw [map_smul, smul_eq_mul] at he
    exact lt_of_lt_of_le (by positivity) he
  have hf := fraction_pos hM
  have h₀ : 0 ≤ u := by unfold u; positivity
  have h₁ : u ≤ (M^2)⁻¹/2 := by
    have he := mass_mono P (h.conj hU hM hc).2
    rw [map_smul,smul_eq_mul] at he
    unfold u
    rw [div_le_iff₀ hp]
    refine (mul_le_mul_of_nonneg_left he hf.le).trans_eq ?_
    rw [fraction, expansion]
    field_simp

  let Y := (2*M^2) • (Q - u • B)
  have hy : Test (expansion M * L) Y := remainder h hU hM hc h₀ h₁
  refine ⟨Y,hy,?_,?_⟩
  · unfold Y Q
    rw [← Complex.coe_smul, ← Complex.coe_smul]
    exact (((hu.mul hs).mul hu.star).sub (hs.smul _)).smul _
  have hh : 0 < mass P (Q - u • B) := by
    have he := hy.mass_pos hP
    unfold Y at he
    rw [map_smul,smul_eq_mul] at he
    exact pos_of_mul_pos_right he (by positivity)
  have he₁ : mass P (Q - u • B) = (1 - fraction M) * mass P Q := by
    rw [map_sub,map_smul,smul_eq_mul,show u = fraction M * mass P Q / mass P B from rfl,
      div_mul_cancel₀ _ hp.ne',sub_mul,one_mul]
  have he₂ : numerator P A (Q-u • B) =
      numerator P A Q - u * numerator P A B := by rw [map_sub,map_smul,smul_eq_mul]
  have hf' : 0 < 1 - fraction M := sub_pos.mpr (fraction_lt hM)
  change probe P A Q = _
  rw [show Y = (2*M^2) • (Q-u • B) from rfl,probe_smul P A _ (by positivity),
    probe,probe,probe,he₁,he₂]
  unfold u
  field_simp
  ring

end Mbl.Heisenberg.Thermal
