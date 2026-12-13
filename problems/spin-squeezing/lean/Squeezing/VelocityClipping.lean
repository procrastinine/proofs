module

public import Squeezing.VelocityProjection

@[expose] public section

/-!
# Removing the large velocities in a prepared state

At each step only the spectral interval between K and 2K has to be
controlled. The quadratic projection bound leaves a geometric sum even
after multiplication by the velocity. The argument stops exactly when the
cutoff exceeds the largest eigenvalue in absolute value.
-/

noncomputable section
namespace Squeezing.Velocity
open GuardHilbert TowerIdentity ChainOperators Ward HybridGibbs Conjecture
open scoped InnerProductSpace

variable {N : ℕ} {H D U : Op N} {β L K : ℝ}
  {ι : Type*} [Fintype ι] {b : OrthonormalBasis ι ℂ (Space N)} {d : ι → ℝ}

theorem on_basis {A B : Op N} (b : OrthonormalBasis ι ℂ (Space N))
    (he : ∀ i, A (b i) = B (b i)) : A = B := by
  apply ContinuousLinearMap.ext
  intro v
  rw [←b.sum_repr v]
  simp only [map_sum,map_smul,he]

theorem cutoff_apply (b : OrthonormalBasis ι ℂ (Space N)) (d : ι → ℝ) (K : ℝ) (i : ι) :
    tail b d K (b i) = if K ≤ |d i| then b i else 0 := by
  rw [tail,spectral_level]
  split <;> simp

theorem tail_empty (hd : ∀ i, D (b i) = (d i:ℂ) • b i) (hk : ‖D‖ < K) :
    tail b d K = 0 := by
  apply on_basis b
  intro i
  have hh := D.le_opNorm (b i)
  rw [hd,norm_smul,b.norm_eq_one,mul_one,mul_one,Complex.norm_real,Real.norm_eq_abs] at hh
  rw [cutoff_apply,ite_eq_right (not_le.mpr (hh.trans_lt hk))]
  rfl

theorem tail_nested (b : OrthonormalBasis ι ℂ (Space N)) (d : ι → ℝ) {J : ℝ} (hk : K ≤ J) :
    tail b d J * tail b d K = tail b d J := by
  apply on_basis b
  intro i
  rw [mul_apply_eq_comp,cutoff_apply]
  split
  · rfl
  rename_i hi
  rw [map_zero,cutoff_apply,ite_eq_right (fun hj => hi (hk.trans hj))]

theorem clip_norm (hd : ∀ i, D (b i) = (d i:ℂ) • b i) (hk : 0 ≤ K) :
    ‖D-D*tail b d K‖ ≤ K := by
  have ht : D-D*tail b d K = spectral b (fun i => if K ≤ |d i| then 0 else d i) := by
    apply on_basis b
    intro i
    rw [sub_apply,mul_apply_eq_comp,cutoff_apply,spectral_level]
    split <;> simp [hd]
  rw [ht]
  apply spectral_norm b hk
  intro i
  split
  · simpa
  exact (not_le.mp ‹¬ K ≤ |d i|›).le

theorem peel (h : H.toLinearMap.IsSymmetric)
    (hd : ∀ i, D (b i) = (d i:ℂ) • b i) (hk : 0 < K) :
    thermal H (D * tail b d K * U) β ≤ 2*K*thermal H (tail b d K * U) β +
      thermal H (D * tail b d (2*K) * U) β := by
  have he : D * tail b d K * U =
      (D-D*tail b d (2*K)) * (tail b d K * U) + D * tail b d (2*K) * U := by
    rw [sub_mul,←mul_assoc,←mul_assoc,mul_assoc D (tail b d (2*K)),
      tail_nested b d (by linarith : K ≤ 2*K),sub_add_cancel]
  rw [he]
  exact (thermal_add h).trans (add_le_add_left
    ((thermal_mul h).trans (mul_le_mul_of_nonneg_right
      (clip_norm hd (by positivity)) thermal_nonneg)) _)

theorem clipped (h : H.toLinearMap.IsSymmetric)
    (hd : ∀ i, D (b i) = (d i:ℂ) • b i)
    (hg : ∀ x, mgf H D β x ≤ Real.exp (L*x^2))
    (hβ : 0 < β) (hl : 0 < L) (hk : 0 < K) :
    K * thermal H (D * tail b d K * U) β ≤ 4 * projectionCost β L * work H U β := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (‖D‖/K) (by norm_num : (1:ℝ)<2)
  rw [div_lt_iff₀ hk] at hn
  induction n generalizing K with
  | zero =>
    rw [pow_zero,one_mul] at hn
    rw [tail_empty hd hn,mul_zero,zero_mul]
    have hz : thermal H (0:Op N) β ≤ 0 := (thermal_le_norm h).trans_eq norm_zero
    exact (mul_nonpos_of_nonneg_of_nonpos hk.le hz).trans
      (mul_nonneg (mul_nonneg (by norm_num) (projectionCost_nonneg hβ hl)) work_nonneg)
  | succ n ih =>
    rw [pow_succ,mul_assoc] at hn
    have hp := mul_le_mul_of_nonneg_left (peel (U:=U) (β:=β) h hd hk) hk.le
    linarith only [hp,ih (by positivity : 0 < 2*K) hn,projected (U:=U) h hd hg hβ hl hk]

theorem left_product (h : H.toLinearMap.IsSymmetric) (s : D.toLinearMap.IsSymmetric)
    (hg : ∀ x, mgf H D β x ≤ Real.exp (L*x^2))
    (hβ : 0 < β) (hl : 0 < L) (hk : 0 < K) :
    thermal H (D*U) β ≤ K * thermal H U β + 4 * projectionCost β L * work H U β / K := by
  obtain ⟨b,d,hd⟩ := eigenbasis _ s
  have hr : D*U = (D-D*tail b d K)*U + D*tail b d K*U := by rw [sub_mul,sub_add_cancel]
  rw [hr]
  exact (thermal_add h).trans (add_le_add
    ((thermal_mul h).trans (mul_le_mul_of_nonneg_right (clip_norm hd hk.le) thermal_nonneg))
    ((le_div_iff₀' hk).mpr (clipped h hd hg hβ hl hk)))

theorem work_one (h : H.toLinearMap.IsSymmetric) : work H 1 β ≤ 1 := by
  have ht : comm H 1 = 0 := by
    change H*1-1*H=0
    rw [mul_one,one_mul,sub_self]
  rw [work,ht]
  have hz : thermal H (0:Op N) β ≤ 0 := (thermal_le_norm h).trans_eq norm_zero
  have ho : ‖(1:Op N)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [one_apply_eq_self,one_mul]
  linarith only [ho,hz]

theorem right_product (h : H.toLinearMap.IsSymmetric) (s : D.toLinearMap.IsSymmetric)
    (hg : ∀ x, mgf H D β x ≤ Real.exp (L*x^2))
    (hβ : 0 < β) (hl : 0 < L) (hk : 0 < K) {R : ℝ} (hr : 0 < R) :
    thermal H (U*D) β ≤ 3 * Real.exp (β*R) * K * thermal H U β +
      ‖U‖ * (4 * projectionCost β L / K + thermal H (comm H D) β / R) := by
  obtain ⟨b,d,hd⟩ := eigenbasis _ s
  have ht := clipped (U:=1) h hd hg hβ hl hk
  rw [mul_one] at ht
  have hc := ht.trans (mul_le_mul_of_nonneg_left (work_one h)
    (mul_nonneg (by norm_num) (projectionCost_nonneg hβ hl)))
  rw [mul_one] at hc
  refine (split_product h hr hβ.le (D-D*tail b d K)).trans (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (clip_norm hd hk.le)
      (by positivity)) thermal_nonneg) (mul_le_mul_of_nonneg_left
      (add_le_add_left ?_ _) (norm_nonneg _)))
  rw [sub_sub_cancel]
  exact (le_div_iff₀' hk).mpr hc

end Squeezing.Velocity
