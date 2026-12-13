module

public import Squeezing.GraphEnergyMeanReduction

@[expose] public section

/-!
# The field along the one-site Bloch vector

The square of this field is a scalar, giving both the bound on the
Bloch radius and an explicit formula for the exponential. The formula
includes sites with zero local polarization.
-/

noncomputable section
namespace Squeezing.GraphEnergy.MeanField
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open GibbsSymmetry NormedSpace
variable {N : ℕ} {σ A : Op N} {r : ℝ} {i j : Fin N}

def atSite (i : Fin N) (x y z : ℝ) : Op N :=
  (x:ℂ) • localOp X i + (y:ℂ) • localOp Y i + (z:ℂ) • localOp Z i

def aligned (σ : Op N) (i : Fin N) := atSite i (mag σ X i) (mag σ Y i) (mag σ Z i)

def radius (σ : Op N) (i : Fin N) := Real.sqrt (magSq σ i)

theorem radius_sq (σ : Op N) (i : Fin N) : radius σ i ^ 2 = magSq σ i :=
  Real.sq_sqrt (magSq_nonneg σ i)

theorem site_symm (i : Fin N) (x y z : ℝ) : (atSite i x y z).toLinearMap.IsSymmetric :=
  ((scalar_symmetric (x_axis.pauli i).1 x).add (scalar_symmetric (y_axis.pauli i).1 y)).add
    (scalar_symmetric (z_axis.pauli i).1 z)

theorem site_square (i : Fin N) (x y z : ℝ) :
    atSite i x y z * atSite i x y z = ((x^2+y^2+z^2:ℝ):ℂ) • (1:Op N) := by
  simp only [atSite,add_mul,mul_add,scalar_mul,mul_scalar,
    xy_anti i,yz_anti i,zx_anti i,x_axis.square i,y_axis.square i,z_axis.square i]
  push_cast
  module

theorem aligned_square (σ : Op N) (i : Fin N) :
    aligned σ i * aligned σ i = ((radius σ i ^ 2:ℝ):ℂ) • (1:Op N) := by
  rw [aligned,site_square,radius_sq]
  rfl

theorem aligned_mean (σ : Op N) (i : Fin N) :
    mean σ (aligned σ i) = magSq σ i := by
  rw [aligned,atSite,mean_add,mean_add,mean_scale,mean_scale,mean_scale]
  unfold magSq mag
  ring

theorem radius_bounds (d : Density σ) (i : Fin N) : 0 ≤ radius σ i ∧ radius σ i ≤ 1 := by
  have hv := mean_variance d.positive d.trace
    (show (aligned σ i).toLinearMap.IsSymmetric from site_symm _ _ _ _)
  rw [aligned_mean,sq (aligned σ i),aligned_square,radius_sq,mean_scale,mean_one d.trace,
    mul_one] at hv
  refine ⟨Real.sqrt_nonneg _,?_⟩
  apply Real.sqrt_le_iff.mpr
  exact ⟨zero_le_one,by nlinarith only [hv]⟩

theorem commutes_off (B : Single) (h : i ≠ j) (x y z : ℝ) :
    Commute (localOp B i) (atSite j x y z) :=
  ((commute_scale (site_commute _ _ _ _ h) _).add_right
    (commute_scale (site_commute _ _ _ _ h) _)).add_right
      (commute_scale (site_commute _ _ _ _ h) _)

theorem aligned_commutes (σ : Op N) (h : i ≠ j) :
    Commute (aligned σ i) (aligned σ j) := by
  unfold aligned
  unfold atSite at *
  exact ((HybridQuench.commute_scalar (commutes_off X h _ _ _) _).add_left
    (HybridQuench.commute_scalar (commutes_off Y h _ _ _) _)).add_left
      (HybridQuench.commute_scalar (commutes_off Z h _ _ _) _)

theorem two_levels (h₂ : A*A=((r^2:ℝ):ℂ) • (1:Op N)) {v : Space N} (hv : v ≠ 0)
    {e : ℝ} (he : A v = (e:ℂ) • v) : e=r ∨ e = -r := by
  have hh := DFunLike.congr_fun h₂ v
  rw [mul_apply_eq_comp,he,map_smul,he,smul_smul,smul_apply,one_apply_eq_self,←sq,
    ←Complex.ofReal_pow] at hh
  exact eq_or_eq_neg_of_sq_eq_sq _ _ (Complex.ofReal_injective (smul_left_injective ℂ hv hh))

theorem two_values (a : ℝ) {e : ℝ} (he : e=r ∨ e = -r) :
    Real.exp (a*e) = Real.cosh (a*r) + (Real.sinh (a*r)/r)*e := by
  rcases eq_or_ne r 0 with rfl | hr
  · rcases he with h|h <;> simp [h]
  rcases he with h|h
  · rw [h,div_mul_cancel₀ _ hr,Real.cosh_add_sinh]
  rw [h,mul_neg,mul_neg,div_mul_cancel₀ _ hr,←sub_eq_add_neg,Real.cosh_sub_sinh]

theorem exp_line (hs : A.toLinearMap.IsSymmetric) (h₂ : A*A=((r^2:ℝ):ℂ) • (1:Op N))
    (a : ℝ) :
    exp ((a:ℂ) • A) = (Real.cosh (a*r):ℂ) • (1:Op N) +
      ((Real.sinh (a*r)/r:ℝ):ℂ) • A := by
  obtain ⟨b,E,he⟩ := eigenbasis A hs
  apply Velocity.on_basis b
  intro i
  have hh : ((a:ℂ) • A) (b i) = ((a*E i:ℝ):ℂ) • b i := by
    rw [smul_apply,he,smul_smul,Complex.ofReal_mul]
  rw [exp_eigen _ _ _ hh,←Complex.ofReal_exp,two_values a
    (two_levels h₂ (b.orthonormal.ne_zero i) (he i)),add_apply,smul_apply,one_apply_eq_self,
    smul_apply,he,smul_smul,←add_smul,Complex.ofReal_add,Complex.ofReal_mul]

end Squeezing.GraphEnergy.MeanField
