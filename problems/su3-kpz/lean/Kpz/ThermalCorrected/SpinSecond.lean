import Kpz.ThermalCorrected.SpinTensor

/-!
# Second-order transfer and the mixed third-order response

For the mixed term one physical vector can be any vector operator.
In particular its components may contain overlapping corrections.
-/

noncomputable section
namespace Kpz.ThermalTransport.FiniteRow.SpinMoment

open Kpz.Yangian.Corrected Complex Matrix Kpz.LaxFamily Kpz.ThermalCurrent
open scoped Kronecker
attribute [local instance 100] LieRing.ofAssociativeRing

variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {T : Cartesian (Matrix α α ℂ)} {Q Z : Cartesian (Matrix ι ι ℂ)}
variable {P : Matrix ι ι ℂ}

def axis (T : Cartesian (Matrix α α ℂ)) (ι : Type) [DecidableEq ι] :
    Matrix (α × ι) (α × ι) ℂ := T 2 ⊗ₖ (1 : Matrix ι ι ℂ)

lemma first_ad (h : Cartesian.Vector T T) (Q : Cartesian (Matrix ι ι ℂ)) :
    ⁅spinBond T Q,axis T ι⁆ = I • (T 0 ⊗ₖ Q 1 - T 1 ⊗ₖ Q 0) := by
  have he (i : Fin 3) : ⁅T i ⊗ₖ Q i,axis T ι⁆ = ⁅T i,T 2⁆ ⊗ₖ Q i := by
    rw [axis,Ring.lie_def,Ring.lie_def,← mul_kronecker_mul,← mul_kronecker_mul,
      Matrix.one_mul,Matrix.mul_one,sub_kron]
  rw [spinBond,Fin.sum_univ_three,add_lie,add_lie,he,he,he,h.xz,h.yz,h.zz,
    zero_kronecker,← neg_smul,smul_kronecker,smul_kronecker,neg_smul,smul_sub]
  abel

lemma trace_spin (h : Invariant (ntrL α) T) (Q : Cartesian (Matrix ι ι ℂ))
    (i : Fin 3) (U : Matrix ι ι ℂ) :
    trL ⁅spinBond T Q,T i ⊗ₖ U⁆ = variance (ntrL α) T • ⁅Q i,U⁆ := by
  rw [spinBond,Fin.sum_univ_three,add_lie,add_lie,trL_add,trL_add]
  fin_cases i <;> simp [trace_bracket,h.second]

lemma contract_spin (h : Invariant (state P) Q) (T : Cartesian (Matrix α α ℂ))
    (i : Fin 3) (X : Matrix α α ℂ) :
    contract P ⁅spinBond T Q,X ⊗ₖ Q i⁆ = variance (state P) Q • ⁅T i,X⁆ := by
  rw [spinBond,Fin.sum_univ_three,add_lie,add_lie,map_add,map_add]
  fin_cases i <;> simp [contract_bracket _ _ _ (h.static _),h.second]

theorem physical_second (h : Cartesian.Vector T T) (hp : Invariant (state P) Q) :
    contract P ⁅spinBond T Q,⁅spinBond T Q,axis T ι⁆⁆ =
      (2*variance (state P) Q) • T 2 := by
  rw [first_ad h,comm_smul,lie_sub,map_smul,map_sub,contract_spin hp,
    contract_spin hp,h.yx,h.xy]
  simp only [smul_sub,smul_neg,smul_smul,mul_left_comm I (variance _ _),I_mul_I,
    mul_neg_one,neg_smul,neg_neg,two_mul,add_smul,sub_neg_eq_add]

private lemma traced (h : Invariant (ntrL α) T) (Q Z : Cartesian (Matrix ι ι ℂ)) :
    trL ⁅spinBond T Q,⁅spinBond T Z,axis T ι⁆⁆ =
      I • (variance (ntrL α) T • ⁅Q 0,Z 1⁆ - variance (ntrL α) T • ⁅Q 1,Z 0⁆) := by
  rw [first_ad h.spin,comm_smul,lie_sub,trL_smul,trL_sub,trace_spin h,trace_spin h]

theorem left_mixed (h : Invariant (ntrL α) T) (hz : Cartesian.Vector Q Z) :
    trL ⁅spinBond T Q,⁅spinBond T Z,axis T ι⁆⁆ =
      -((2*variance (ntrL α) T) • Z 2) := by
  rw [traced h,hz.xy,hz.yx]
  simp only [smul_add,smul_neg,smul_smul,mul_left_comm I (variance _ _),I_mul_I,
    mul_neg_one,neg_smul,two_mul,add_smul,sub_neg_eq_add,neg_add]

theorem right_mixed (h : Invariant (ntrL α) T) (hz : Cartesian.Vector Q Z) :
    trL ⁅spinBond T Z,⁅spinBond T Q,axis T ι⁆⁆ =
      -((2*variance (ntrL α) T) • Z 2) := by
  rw [← left_mixed h hz,traced h,traced h,hz.xy,hz.yx,
    ← lie_skew (Z 0) (Q 1),← lie_skew (Z 1) (Q 0),hz.xy,hz.yx,neg_neg]

end Kpz.ThermalTransport.FiniteRow.SpinMoment
