module

public import Squeezing.VelocityMultiplier

@[expose] public section

/-!
# Transfer to preparations with bounded energy change

A preparation is any finite family of operators. Its cost controls the sum
of squared operator norms and squared energy changes in the initial Gibbs
ensemble. A transfer bound uniform in the size of the family suffices even
when that size grows with the volume.
-/

noncomputable section
namespace Squeezing.Velocity
open GuardHilbert TowerIdentity ChainOperators Ward HybridGibbs Conjecture

variable {N : ℕ} {H D Z U : Op N} {β L K C : ℝ}
  {ι : Type*} [Fintype ι] {b : OrthonormalBasis ι ℂ (Space N)} {d : ι → ℝ}

theorem far_cost (h : H.toLinearMap.IsSymmetric) [Nonempty ι] {E : ι → ℝ}
    (he : ∀ i, H (b i) = (E i:ℂ) • b i) {R : ℝ} :
    work H (far b E R U) β ≤ 4 * work H U β := by
  unfold work
  linarith only [far_norm (b:=b) (E:=E) (R:=R) (U:=U),
    far_work (U:=U) (R:=R) (β:=β) h he,thermal_nonneg (H:=H) (A:=comm H U) (β:=β)]

def transferCost (H Z : Op N) (β C K : ℝ) :=
  3*Real.exp (β*K^2)*thermal H Z β + 5*C/K

theorem transferCost_nonneg (hc : 0 ≤ C) (hk : 0 < K) : 0 ≤ transferCost H Z β C K :=
  add_nonneg (mul_nonneg (by positivity) thermal_nonneg) (by positivity)

theorem Multiplier.transfer (m : Multiplier H Z β C)
    (h : H.toLinearMap.IsSymmetric) (hβ : 0 ≤ β) (hk : 0 < K) :
    thermal H (Z*U) β ≤ transferCost H Z β C K * work H U β := by
  obtain ⟨b,E,he⟩ := eigenbasis _ h
  have hn := (near_product (U:=U) (A:=Z) h he (sq_pos_of_pos hk) hβ).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_le_work (H:=H) (β:=β)) (by positivity))
      thermal_nonneg)
  have hf : K * thermal H (far b E (K^2) U) β ≤ work H U β / K := by
    rw [le_div_iff₀' hk,←mul_assoc,←sq]
    exact (far_thermal h he (sq_pos_of_pos hk)).trans energy_le_work
  have hr := (m.bound (far b E (K^2) U) hk).trans
    (mul_le_mul_of_nonneg_left (add_le_add hf
      (div_le_div_of_nonneg_right (far_cost h he) hk.le)) m.positive)
  have hu : Z*U = Z*near b E (K^2) U + Z*far b E (K^2) U := by
    rw [far,←mul_add,add_sub_cancel]
  rw [hu]
  refine (thermal_add h).trans ((add_le_add hn hr).trans_eq ?_)
  unfold transferCost
  ring

variable {α : Type*} [Fintype α]

def prepared (H Z : Op N) (T : α → Op N) (β : ℝ) :=
  Real.sqrt (∑ i, thermal H (Z * T i) β ^ 2)

def workload (H : Op N) (T : α → Op N) (β : ℝ) :=
  Real.sqrt (2 * ∑ i, (‖T i‖^2 + thermal H (comm H (T i)) β ^ 2))

theorem prepared_nonneg {T : α → Op N} : 0 ≤ prepared H Z T β := Real.sqrt_nonneg _

theorem workload_nonneg {T : α → Op N} : 0 ≤ workload H T β := Real.sqrt_nonneg _

theorem prepared_bound (T : α → Op N) (hc : 0 ≤ C)
    (hz : ∀ U, thermal H (Z*U) β ≤ C * work H U β) :
    prepared H Z T β ≤ C * workload H T β := by
  apply (sq_le_sq₀ prepared_nonneg (mul_nonneg hc workload_nonneg)).mp
  rw [prepared,workload,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
    Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (pow_le_pow_left₀ thermal_nonneg (hz (T i)) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left work_sq (sq_nonneg _)

theorem prepared_clipping (h : H.toLinearMap.IsSymmetric)
    (hd : ∀ i, D (b i) = (d i:ℂ) • b i)
    (hg : ∀ x, mgf H D β x ≤ Real.exp (L*x^2))
    (hβ : 0 < β) (hl : 0 < L) (hk : 0 < K) (T : α → Op N) :
    prepared H (D * tail b d K) T β ≤ 4 * projectionCost β L / K * workload H T β := by
  have hc := projectionCost_nonneg hβ hl
  refine prepared_bound T (by positivity) fun U => ?_
  rw [div_mul_eq_mul_div,le_div_iff₀' hk]
  exact clipped h hd hg hβ hl hk

theorem Multiplier.prepared (m : Multiplier H Z β C)
    (h : H.toLinearMap.IsSymmetric) (hβ : 0 ≤ β) (hk : 0 < K) (T : α → Op N) :
    prepared H Z T β ≤ transferCost H Z β C K * workload H T β :=
  prepared_bound T (transferCost_nonneg m.positive hk) (fun _ => m.transfer h hβ hk)

end Squeezing.Velocity
