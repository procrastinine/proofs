module

public import Squeezing.VelocityEntropy
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-!
# The thermal norm

For each operator A the norm is the root mean square length of A applied
to a Gibbs-distributed energy eigenvector. The column representation is
linear in A and is useful when estimating integrals of observables.
-/

noncomputable section
namespace Squeezing.Ward
open GuardHilbert TowerIdentity ChainOperators HybridGibbs Conjecture
  QuarticThermal.Distance Velocity MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ} {H A B : Op N} {β : ℝ}
  {ι : Type*} [Fintype ι] {b : OrthonormalBasis ι ℂ (Space N)} {E : ι → ℝ}

def thermal (H A : Op N) (β : ℝ) := Real.sqrt (gibbs H (star A * A) β)

theorem thermal_nonneg {H A : Op N} {β : ℝ} : 0 ≤ thermal H A β := Real.sqrt_nonneg _

theorem thermal_form (he : ∀ i, H (b i) = (E i:ℂ) • b i) :
    gibbs H (star A * A) β = ∑ i, law E β i * ‖A (b i)‖^2 := by
  rw [gibbs_basis he]
  simp only [expval,mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right,norm_square]

theorem thermal_sq (h : H.toLinearMap.IsSymmetric) :
    thermal H A β ^ 2 = gibbs H (star A * A) β := by
  obtain ⟨b,E,he⟩ := eigenbasis _ h
  apply Real.sq_sqrt
  rw [thermal_form he]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (law_pos E β i).le (sq_nonneg _)

theorem thermal_basis [Nonempty ι] (he : ∀ i, H (b i) = (E i:ℂ) • b i) :
    thermal H A β ^ 2 = ∑ i, law E β i * ‖A (b i)‖^2 := by
  rw [thermal,thermal_form he,Real.sq_sqrt]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (law_pos E β i).le (sq_nonneg _)

def thermalColumns (b : OrthonormalBasis ι ℂ (Space N)) (E : ι → ℝ) (β : ℝ) :
    Op N →L[ℂ] PiLp 2 (fun _ : ι => Space N) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => WithLp.toLp 2 (fun i => (Real.sqrt (law E β i):ℂ) • A (b i))
    map_add' := by
      intro A B
      rw [←WithLp.toLp_add]
      exact congrArg (WithLp.toLp 2) (funext fun i => smul_add _ (A (b i)) (B (b i)))
    map_smul' := by
      intro z A
      rw [←WithLp.toLp_smul]
      exact congrArg (WithLp.toLp 2) (funext fun i => smul_comm _ z (A (b i))) }

theorem thermal_eq_norm [Nonempty ι] (he : ∀ i, H (b i) = (E i:ℂ) • b i) :
    thermal H A β = ‖thermalColumns b E β A‖ := by
  apply (sq_eq_sq₀ thermal_nonneg (norm_nonneg _)).mp
  rw [thermal_basis he,PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = ‖(Real.sqrt (law E β i):ℂ) • A (b i)‖^2
  rw [norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (law_pos _ _ _).le]

theorem thermal_le_norm (h : H.toLinearMap.IsSymmetric) : thermal H A β ≤ ‖A‖ := by
  obtain ⟨b,E,he⟩ := eigenbasis _ h
  apply (sq_le_sq₀ thermal_nonneg (norm_nonneg _)).mp
  rw [thermal_basis he]
  calc
    _ ≤ ∑ i, law E β i * ‖A‖^2 := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (law_pos _ _ _).le
      simpa only [b.norm_eq_one,mul_one] using A.le_opNorm (b i)
    _ = _ := by rw [←Finset.sum_mul,sum_law,one_mul]

theorem thermal_mul (h : H.toLinearMap.IsSymmetric) :
    thermal H (A*B) β ≤ ‖A‖ * thermal H B β := by
  obtain ⟨b,E,he⟩ := eigenbasis _ h
  apply (sq_le_sq₀ thermal_nonneg (mul_nonneg (norm_nonneg _) thermal_nonneg)).mp
  rw [mul_pow,thermal_basis he,thermal_basis he,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm (‖A‖^2),←mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2)
    (law_pos _ _ _).le

theorem thermal_add (h : H.toLinearMap.IsSymmetric) :
    thermal H (A+B) β ≤ thermal H A β + thermal H B β := by
  obtain ⟨b,E,he⟩ := eigenbasis _ h
  simp only [thermal_eq_norm he,map_add]
  exact norm_add_le _ _

theorem thermal_sub (h : H.toLinearMap.IsSymmetric) :
    thermal H (A-B) β ≤ thermal H A β + thermal H B β := by
  obtain ⟨b,E,he⟩ := eigenbasis _ h
  simp only [thermal_eq_norm he,map_sub]
  exact norm_sub_le _ _

theorem thermal_smul (h : H.toLinearMap.IsSymmetric) {z : ℂ} :
    thermal H (z • A) β = ‖z‖ * thermal H A β := by
  obtain ⟨b,E,he⟩ := eigenbasis _ h
  rw [thermal_eq_norm he,map_smul,norm_smul,thermal_eq_norm he]

theorem thermal_sum (h : H.toLinearMap.IsSymmetric) {α : Type*}
    {s : Finset α} {T : α → Op N} :
    thermal H (∑ i ∈ s, T i) β ≤ ∑ i ∈ s, thermal H (T i) β := by
  obtain ⟨b,E,he⟩ := eigenbasis _ h
  simp only [thermal_eq_norm he,map_sum]
  exact norm_sum_le _ _

theorem thermal_integral (h : H.toLinearMap.IsSymmetric) {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {T : α → Op N} (hi : Integrable T μ) :
    thermal H (∫ i, T i ∂μ) β ≤ ∫ i, thermal H (T i) β ∂μ := by
  obtain ⟨b,E,he⟩ := eigenbasis _ h
  simp only [thermal_eq_norm he,←ContinuousLinearMap.integral_comp_comm _ hi]
  exact norm_integral_le_integral_norm _

end Squeezing.Ward
