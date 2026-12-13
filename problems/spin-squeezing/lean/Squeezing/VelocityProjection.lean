module

public import Squeezing.VelocityBins

@[expose] public section

/-!
# A spectral tail after a bounded change of energy

If a spectral projection has Gaussian Gibbs weight, its root mean square
after an arbitrary operator U decreases at least quadratically in the
cutoff. The two costs are the operator norm and the root mean square energy
change of U. There is no locality assumption on U.
-/

noncomputable section
namespace Squeezing.Velocity
open GuardHilbert TowerIdentity ChainOperators Ward HybridGibbs Conjecture
  QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {H D U : Op N} {β L K : ℝ}
  {ι : Type*} [Fintype ι] {b : OrthonormalBasis ι ℂ (Space N)} {d : ι → ℝ}

def work (H U : Op N) (β : ℝ) := ‖U‖ + thermal H (comm H U) β

theorem work_nonneg : 0 ≤ work H U β := add_nonneg (norm_nonneg _) thermal_nonneg

theorem norm_le_work : ‖U‖ ≤ work H U β := le_add_of_nonneg_right thermal_nonneg

theorem energy_le_work : thermal H (comm H U) β ≤ work H U β :=
  le_add_of_nonneg_left (norm_nonneg _)

theorem work_sq :
    work H U β ^ 2 ≤ 2 * (‖U‖^2 + thermal H (comm H U) β ^ 2) := by
  unfold work
  linarith only [sq_nonneg (‖U‖ - thermal H (comm H U) β)]

theorem tail_norm : ‖tail b d K‖ ≤ 1 := by
  apply spectral_norm _ zero_le_one
  intro i
  split <;> simp

theorem tail_sq (h : H.toLinearMap.IsSymmetric) :
    thermal H (tail b d K) β ^ 2 = gibbs H (tail b d K) β := by
  obtain ⟨a,E,he⟩ := eigenbasis _ h
  rw [thermal_basis he,gibbs_basis he]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold tail
  rw [spectral_sq,diagonal_form _ b _ (spectral_level _ _)]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  split <;> simp

theorem thermal_tail (h : H.toLinearMap.IsSymmetric)
    (hd : ∀ i, D (b i) = (d i:ℂ) • b i)
    (hg : ∀ x, mgf H D β x ≤ Real.exp (L*x^2)) (hl : 0 < L) (hk : 0 ≤ K) :
    thermal H (tail b d K) β ≤ 2*Real.exp (-(K^2)/(8*L)) := by
  apply (sq_le_sq₀ thermal_nonneg (by positivity)).mp
  rw [tail_sq h,mul_pow,sq (Real.exp _),←Real.exp_add,
    show -(K^2)/(8*L)+ -(K^2)/(8*L)= -(K^2)/(4*L) by ring]
  exact (tail_of_gaussian h hd hg hl hk).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le)

def projectionCost (β L : ℝ) := 96*L+16*β*L

theorem projectionCost_nonneg (hβ : 0 < β) (hl : 0 < L) : 0 ≤ projectionCost β L := by
  unfold projectionCost
  positivity

theorem projected (h : H.toLinearMap.IsSymmetric)
    (hd : ∀ i, D (b i) = (d i:ℂ) • b i)
    (hg : ∀ x, mgf H D β x ≤ Real.exp (L*x^2))
    (hβ : 0 < β) (hl : 0 < L) (hk : 0 < K) :
    K^2*thermal H (tail b d K * U) β ≤ projectionCost β L * work H U β := by
  let R := K^2 / (16*β*L)
  have hr : 0 < R := by unfold R; positivity
  have hw := work_nonneg (H:=H) (U:=U) (β:=β)
  have h₁ : K^2 * Real.exp (β*R) * Real.exp (-(K^2)/(8*L)) ≤ 16*L := by
    rw [mul_assoc,←Real.exp_add,show β*R + -(K^2)/(8*L) = -(K^2/(16*L)) by
      unfold R; field_simp; ring,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    have ht : K^2/(16*L) ≤ Real.exp (K^2/(16*L)) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    exact (div_le_iff₀' (by positivity : 0 < 16*L)).mp ht
  have h₂ : K^2 * (work H U β/R) = 16*β*L * work H U β := by
    unfold R
    field_simp
  have hv := (product_bound (A:=tail b d K) (U:=U) (β:=β) h hr hβ.le).trans
    (add_le_add (mul_le_mul
      (mul_le_mul_of_nonneg_left norm_le_work (by positivity)) (thermal_tail h hd hg hl hk.le)
      thermal_nonneg (by positivity)) (mul_le_mul tail_norm
      (div_le_div_of_nonneg_right energy_le_work hr.le)
      (div_nonneg thermal_nonneg hr.le) zero_le_one))
  refine (mul_le_mul_of_nonneg_left hv (sq_nonneg K)).trans ?_
  unfold projectionCost
  linarith only [mul_le_mul_of_nonneg_right h₁ hw,h₂]

end Squeezing.Velocity
