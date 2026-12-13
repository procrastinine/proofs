module

public import Squeezing.DiffuseBasis

@[expose] public section

/-!
# A product-state Poincaré inequality for a quantum observable
-/

noncomputable section
namespace Squeezing.DiffuseSpin
open Filter ChainOperators Exchange Mixed
open scoped Topology InnerProductSpace

variable {N : ℕ} {p : ℝ}

open GraphEnergy SpinTraces HybridCasimir OAT TowerIdentity Velocity GuardHilbert Conjecture
open Ward hiding ad
open HybridProduct GraphEnergy.Thermal
variable {A : Op N}

theorem product_density (N : ℕ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    Density (state N p 0) := by
  refine ⟨ContinuousLinearMap.nonneg_iff_isPositive.mpr ?_,(signs N hp hu).trace 0⟩
  refine ⟨Mixed.symmetric _ _,fun v => ?_⟩
  have hs : ⟪state N p 0 v,v⟫_ℂ = ⟪v,state N p 0 v⟫_ℂ := Mixed.symmetric _ _ _ _
  change 0 ≤ (⟪state N p 0 v,v⟫_ℂ).re
  rw [hs]
  exact (signs N hp hu).positive _ _

theorem product_rms (hp : 0 ≤ p) (hu : p ≤ 1) (B : Op N) :
    prepared (state N p 0) B ^2 = average (law p) (fun b => ‖B (ket b)‖^2) := by
  rw [prepared_sq (product_density N hp hu).positive,state,mixture_mean]
  congr 1
  ext b
  rw [twisted_initial,expval,mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right,norm_square]

theorem product_mean (p : ℝ) (A : Op N) :
    mean (state N p 0) A = average (law p) (fun b => expval A (ket b)) := by
  simp only [state,mixture_mean,twisted_initial]

theorem average_le (hp : 0 ≤ p) (hu : p ≤ 1) {f g : Config N → ℝ}
    (h : ∀ b, f b ≤ g b) : average (law p) f ≤ average (law p) g :=
  Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h b) (law_nonnegative hp hu b)

/-- A bound by two one-site commutators per spin. It holds at both endpoints
of the polarization interval, including a pure initial state. -/
theorem poincare (hp : 0 ≤ p) (hu : p ≤ 1) (h : A.toLinearMap.IsSymmetric) :
    prepared (state N p 0) A ^2 - mean (state N p 0) A ^2 ≤
      ∑ i, (prepared (state N p 0) (ad (localOp X i) A)^2 +
            prepared (state N p 0) (ad (localOp Z i) A)^2) := by
  let f b := expval A (ket b)
  have ha := average_le hp hu (pure_variance h)
  rw [average_sub,average_sum] at ha
  have hb := (Signs.variance hp hu f).trans
    (Finset.sum_le_sum fun i _ => average_le hp hu (sign_cost A i))
  simp only [product_rms hp hu,product_mean,Finset.sum_add_distrib]
  change _ ≤ (∑ i, average (law p) (fun b => ‖comm (localOp X i) A (ket b)‖ ^ 2)) +
      ∑ i, average (law p) (fun b => ‖comm (localOp Z i) A (ket b)‖ ^ 2)
  exact le_trans (le_of_eq (sub_add_sub_cancel _ (average (law p) (fun b => f b^2)) _).symm)
    (add_le_add ha hb)

theorem poincare_norm (hp : 0 ≤ p) (hu : p ≤ 1) (h : A.toLinearMap.IsSymmetric) :
    prepared (state N p 0) A ^2 - mean (state N p 0) A ^2 ≤
      ∑ i, (‖ad (localOp X i) A‖^2 + ‖ad (localOp Z i) A‖^2) := by
  have d := product_density N hp hu
  refine (poincare hp hu h).trans (Finset.sum_le_sum fun i _ => add_le_add ?_ ?_) <;>
    exact pow_le_pow_left₀ prepared_nonneg (prepared_le_norm d.positive d.trace) 2

end Squeezing.DiffuseSpin
