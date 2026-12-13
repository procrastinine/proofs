module

public import Squeezing.GraphEnergyMeanQuadratic

@[expose] public section

/-!
# Centering a perturbation at an isolated site

When a Gibbs score couples a site only to a local field, its mean in
that field factors out of every correlation with the other sites.
For the second site in a bond we may independently subtract the
actual expectation in the trial state.
-/

noncomputable section
namespace Squeezing.GraphEnergy.MeanField
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open GibbsSymmetry NormedSpace
variable {N : ℕ} {σ D : Op N} {i j : Fin N} {A : Single}

theorem trace_axis (ha : Axis A) (hd : ∀ B, Commute (localOp B i) D) :
    basisTrace (localOp A i*D) = 0 := by
  rcases ha with rfl|rfl|rfl
  · exact trace_anti (z_axis.square i) (zx_anti i) (hd Z)
  · exact trace_anti (x_axis.square i) (xy_anti i) (hd X)
  exact trace_anti (y_axis.square i) (yz_anti i) (hd Y)

theorem aligned_anti (σ : Op N) (i : Fin N) (ha : Axis A) :
    aligned σ i * localOp A i + localOp A i * aligned σ i =
      ((2*mag σ A i:ℝ):ℂ) • (1:Op N) := by
  rcases ha with rfl|rfl|rfl <;>
    simp only [aligned,atSite,add_mul,mul_add,scalar_mul,mul_scalar,
      xy_anti i,yz_anti i,zx_anti i,x_axis.square i,y_axis.square i,z_axis.square i] <;>
    push_cast <;> module

theorem trace_aligned_axis (σ : Op N) (ha : Axis A) (hd : ∀ B, Commute (localOp B i) D) :
    basisTrace (aligned σ i * localOp A i * D) = (mag σ A i:ℂ)*basisTrace D := by
  have hh := congrArg (fun T => basisTrace (T*D)) (aligned_anti σ i ha)
  have hs : basisTrace (localOp A i * aligned σ i * D) =
      basisTrace (aligned σ i * localOp A i * D) := by
    rw [mul_assoc,cyclic (localOp A i),mul_assoc,←(hd A).eq,mul_assoc]
  change basisTrace ((_+_)*D) = basisTrace (_*D) at hh
  rw [add_mul,trace_add,hs,scalar_mul,one_mul,trace_smul] at hh
  push_cast at hh
  linear_combination (1/2:ℂ)*hh

def referenceMag (σ : Op N) (a : ℝ) (A : Single) (i : Fin N) :=
  (Real.sinh (a*radius σ i)/radius σ i*mag σ A i)/Real.cosh (a*radius σ i)

theorem trace_isolated (σ : Op N) (a : ℝ) (ha : Axis A)
    (hd : ∀ B, Commute (localOp B i) D) :
    basisTrace (exp ((a:ℂ) • aligned σ i) * localOp A i * D) =
      (referenceMag σ a A i:ℂ)*basisTrace (exp ((a:ℂ) • aligned σ i)*D) := by
  have hs : (aligned σ i).toLinearMap.IsSymmetric := site_symm _ _ _ _
  rw [trace_insert σ a hd,exp_line hs (aligned_square σ i) a,add_mul,add_mul,
    scalar_mul,scalar_mul,one_mul,scalar_mul,scalar_mul,trace_add,trace_smul,
    trace_smul,trace_axis ha hd,trace_aligned_axis σ ha hd,mul_zero,zero_add,referenceMag]
  have hc : (Real.cosh (a*radius σ i):ℂ) ≠ 0 := by
    exact_mod_cast (Real.cosh_pos _).ne'
  simp only [Complex.ofReal_div,Complex.ofReal_mul]
  field_simp

theorem referenceMag_le (σ : Op N) (a : ℝ) (ha : Axis A) (i : Fin N) :
    |referenceMag σ a A i| ≤ 1 := by
  have hs : |mag σ A i| ≤ radius σ i := by
    have hr : 0 ≤ radius σ i := Real.sqrt_nonneg _
    apply (sq_le_sq₀ (abs_nonneg _) hr).mp
    rw [sq_abs,radius_sq,magSq]
    rcases ha with rfl|rfl|rfl <;>
      linarith only [sq_nonneg (mag σ X i),sq_nonneg (mag σ Y i),sq_nonneg (mag σ Z i)]
  have hh : |Real.tanh (a*radius σ i)| ≤ 1 :=
    abs_le.mpr ⟨(Real.neg_one_lt_tanh _).le,(Real.tanh_lt_one _).le⟩
  rw [referenceMag,show Real.sinh (a*radius σ i)/radius σ i*mag σ A i/
      Real.cosh (a*radius σ i) = Real.tanh (a*radius σ i)*(mag σ A i/radius σ i) by
        rw [Real.tanh_eq_sinh_div_cosh]; ring,abs_mul,abs_div]
  by_cases h : radius σ i = 0
  · simp [h]
  have hr : 0 < |radius σ i| := abs_pos.mpr h
  exact (mul_le_of_le_one_left (by positivity) hh).trans ((div_le_one hr).mpr
    (hs.trans (le_abs_self _)))

def centered (A : Single) (i : Fin N) (x : ℝ) :=
  localOp A i - (x:ℂ) • (1:Op N)

theorem centered_symm (ha : Axis A) (i : Fin N) (x : ℝ) :
    (centered A i x).toLinearMap.IsSymmetric :=
  (ha.pauli i).1.sub (scalar_symmetric (self_one N) _)

theorem centered_norm (ha : Axis A) (i : Fin N) {x : ℝ} (hx : |x| ≤ 1) :
    ‖centered A i x‖ ≤ 2 := by
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,norm_one,mul_one]
  linarith only [ha.norm i,hx]

theorem commute_centered (hd : Commute D (localOp A i)) (x : ℝ) :
    Commute D (centered A i x) :=
  hd.sub_right (commute_scale (Commute.one_right _) _)

def fluct (σ : Op N) (a : ℝ) (A : Single) (i j : Fin N) :=
  centered A i (referenceMag σ a A i) * centered A j (mag σ A j)

theorem fluct_symm (σ : Op N) (a : ℝ) (ha : Axis A) (h : i ≠ j) :
    (fluct σ a A i j).toLinearMap.IsSymmetric := by
  have hh := commute_centered (commute_centered (site_commute A A j i h.symm)
    (referenceMag σ a A i)).symm (mag σ A j)
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
  change star (fluct σ a A i j) = _
  rw [fluct,star_mul,show star (centered A j (mag σ A j)) = _ from
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (centered_symm ha _ _)).star_eq,
    show star (centered A i (referenceMag σ a A i)) = _ from
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (centered_symm ha _ _)).star_eq,hh.eq]

theorem fluct_norm (d : Density σ) (a : ℝ) (ha : Axis A) (i j : Fin N) :
    ‖fluct σ a A i j‖ ≤ 4 := by
  have hm : |mag σ A j| ≤ 1 := (mean_norm d _).trans (ha.norm j)
  exact (norm_mul_le _ _).trans ((mul_le_mul
    (centered_norm ha i (referenceMag_le σ a ha i))
    (centered_norm ha j hm) (norm_nonneg _) (by norm_num)).trans_eq (by norm_num))

theorem fluct_mean (d : Density σ) (a : ℝ) (A : Single) (i j : Fin N) :
    mean σ (fluct σ a A i j) = covariance σ A i j := by
  rw [fluct,centered,centered,sub_mul,mul_sub,mul_scalar,scalar_mul,mul_one,one_mul,
    mean_sub,mean_sub,mean_scale,mean_scale,mean_sub,mean_scale,mean_one d.trace]
  unfold covariance cov mag
  ring

theorem aligned_commute (σ : Op N) (hd : ∀ B, Commute (localOp B i) D) :
    Commute (aligned σ i) D := by
  apply Commute.add_left
  · apply Commute.add_left <;> exact (commute_scale (hd _).symm _).symm
  exact (commute_scale (hd _).symm _).symm

theorem isolated_fluct (σ : Op N) (a : ℝ) (ha : Axis A) (h : i ≠ j)
    (hd : ∀ B, Commute (localOp B i) D) :
    gibbs ((a:ℂ) • aligned σ i + D) (fluct σ a A i j) (-1) = 0 := by
  let +nondep : NormedAlgebra ℚ (Op N) := .restrictScalars ℚ ℂ (Op N)
  let E := exp ((a:ℂ) • aligned σ i)
  let B := centered A j (mag σ A j)
  have h₁ : Commute ((a:ℂ) • aligned σ i) D :=
    (commute_scale (aligned_commute σ hd).symm _).symm
  have h₂ (X) : Commute (localOp X i) (exp D * B) :=
    (hd X).exp_right.mul_right (commute_centered (site_commute X A i j h) _)
  have h₃ := (commute_centered (hd A).exp_right.symm (referenceMag σ a A i)).eq
  have hh : basisTrace (E*exp D*fluct σ a A i j) = 0 := by
    rw [fluct,←mul_assoc,mul_assoc E,h₃]
    change basisTrace (E*(centered A i (referenceMag σ a A i)*exp D)*B) = _
    rw [←mul_assoc E,mul_assoc,centered,mul_sub,mul_scalar,mul_one,sub_mul,scalar_mul,
      trace_sub,trace_smul]
    exact sub_eq_zero.mpr (trace_isolated σ a ha h₂)
  simp only [gibbs,Complex.ofReal_neg,Complex.ofReal_one,neg_neg,one_smul,
    exp_add_of_commute h₁]
  rw [show exp ((a:ℂ) • aligned σ i) = E from rfl,hh,zero_div,Complex.zero_re]

theorem field_fluct (σ : Op N) (a : ℝ) (ha : Axis A) (h : i ≠ j)
    (hd : ∀ B, Commute (localOp B i) D) :
    gibbs (tilted σ a + D) (fluct σ a A i j) (-1) = 0 := by
  classical
  rw [tilted,←Finset.add_sum_erase _ _ (Finset.mem_univ i),add_assoc]
  apply isolated_fluct σ a ha h
  intro B
  refine Commute.add_right ?_ (hd B)
  refine Commute.sum_right _ _ _ (fun k hk => ?_)
  exact commute_scale (commutes_off B (Finset.mem_erase.mp hk).1.symm _ _ _) _

end Squeezing.GraphEnergy.MeanField
