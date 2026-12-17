import Kpz.YangianCorrected.ProjectedLog

/-!
# First and second logarithms of a quotient step

In a product of the form V U⁻¹ P, the commutator for the second
logarithm depends only on differences of first coefficients.
-/

noncomputable section
namespace Kpz.Yangian.Corrected.Conjugation

open PowerSeries Finset
variable {A : Type*} [Ring A] {U V B P : PowerSeries A}

lemma product_initial (hu : coeff 0 U = 1) (hv : coeff 0 V = 1) :
    coeff 0 (U*V) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply,map_mul,← coeff_zero_eq_constantCoeff_apply,
    ← coeff_zero_eq_constantCoeff_apply,hu,hv,mul_one]

lemma add_first (hu : coeff 0 U = 1) (hv : coeff 0 V = 1) :
    coeff 1 (U*V) = coeff 1 U + coeff 1 V := by
  rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [sum_range_succ,hu,hv,add_comm]

lemma remove_first (hu : coeff 0 U = 1) (he : B*U = 1) :
    coeff 0 B = 1 ∧ coeff 1 B = -coeff 1 U ∧ secondLog B = -secondLog U := by
  have hb := congrArg (coeff 0) he
  simp only [coeff_zero_eq_constantCoeff,map_mul,map_one] at hb hu
  rw [hu,mul_one] at hb
  rw [← coeff_zero_eq_constantCoeff] at hb hu
  have hh := add_first hb hu
  rw [he,coeff_one,ite_eq_right (by decide)] at hh
  have hi := eq_neg_of_add_eq_zero_left hh.symm
  have hv := second_mul hb hu
  rw [hi,neg_mul,mul_neg,sub_self,add_zero,he] at hv
  have hz : secondLog (1:PowerSeries A) = 0 := by simp [secondLog]
  rw [hz] at hv
  exact ⟨hb,hi,eq_neg_of_add_eq_zero_left hv.symm⟩

lemma quotient_log (hv : coeff 0 V = 1) (hu : coeff 0 U = 1) (hp : coeff 0 P = 1)
    (he : B*U = 1) :
    let X := coeff 1 V - coeff 1 U
    let Y := coeff 1 P - coeff 1 U
    coeff 0 (V*(B*P)) = 1 ∧
    coeff 1 (V*(B*P)) = coeff 1 P + X ∧
    secondLog (V*(B*P)) = secondLog P + (secondLog V - secondLog U) + (X*Y-Y*X) := by
  obtain ⟨hb,h₁,h₂⟩ := remove_first hu he
  have h₀ := product_initial hb hp
  refine ⟨product_initial hv h₀,?_,?_⟩
  · rw [add_first hv h₀,add_first hb hp,h₁]
    abel
  · rw [second_mul hv h₀,second_mul hb hp,add_first hb hp,h₁,h₂]
    noncomm_ring

end Kpz.Yangian.Corrected.Conjugation

