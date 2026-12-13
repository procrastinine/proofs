module

public import Squeezing.GraphEnergyMeanPinch

@[expose] public section

/-!
# A local two-outcome measurement and its quadratic response

Measuring an involution A and testing the two affine tangents to the
square at the shifted means of B earns exactly Cov(A,B)² when A and
B commute. The identity holds with a deterministic measurement too.
-/

noncomputable section
namespace Squeezing.GraphEnergy.MeanField
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

variable {N : ℕ} {σ A B : Op N}

theorem scalar_symmetric (h : A.toLinearMap.IsSymmetric) (a : ℝ) :
    ((a:ℂ) • A).toLinearMap.IsSymmetric := by
  intro v w
  change ⟪(a:ℂ) • A v,w⟫_ℂ = ⟪v,(a:ℂ) • A w⟫_ℂ
  rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  exact congrArg ((a:ℂ)*·) (h v w)

theorem self_one (N : ℕ) : (1 : Op N).toLinearMap.IsSymmetric := fun _ _ => rfl

def halfProject (A : Op N) := ((1/2:ℝ):ℂ) • ((1:Op N)+A)

theorem half_symm (h : A.toLinearMap.IsSymmetric) :
    (halfProject A).toLinearMap.IsSymmetric :=
  scalar_symmetric (A:=(1:Op N)+A) ((self_one N).add h) (1/2)

theorem half_sq (h : A*A = 1) : halfProject A * halfProject A = halfProject A := by
  rw [halfProject,GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,
    add_mul,one_mul,mul_add,h,mul_one]
  push_cast
  module

theorem other_half (A : Op N) : 1-halfProject A = ((1/2:ℝ):ℂ) • ((1:Op N)-A) := by
  unfold halfProject
  push_cast
  module

theorem pinch_same (A B : Op N) :
    pinch (halfProject A) B B = ((1/2:ℝ):ℂ) • (B + A*B*A) := by
  rw [pinch,other_half,halfProject]
  simp only [GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,
    add_mul,mul_add,sub_mul,mul_sub,one_mul,mul_one]
  push_cast
  module

theorem pinch_add (P A B C D : Op N) :
    pinch P (A+B) (C+D) = pinch P A C + pinch P B D := by
  simp only [pinch,mul_add,add_mul]
  abel

theorem pinch_scale (P A B : Op N) (a : ℝ) :
    pinch P ((a:ℂ) • A) ((a:ℂ) • B) = (a:ℂ) • pinch P A B := by
  simp only [pinch,GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,smul_add]

theorem pinch_sum {ι : Type*} [Fintype ι] (P : Op N) (F G : ι → Op N) :
    pinch P (∑ i, F i) (∑ i, G i) = ∑ i, pinch P (F i) (G i) := by
  simp only [pinch,Finset.mul_sum,Finset.sum_mul,Finset.sum_add_distrib]

theorem half_commute (h : Commute A B) : Commute (halfProject A) B :=
  HybridQuench.commute_scalar ((Commute.one_left B).add_left h) _

def line (A : Op N) (t : ℝ) := ((2*t:ℝ):ℂ) • A - ((t^2:ℝ):ℂ) • (1:Op N)

theorem line_symm (h : A.toLinearMap.IsSymmetric) (t : ℝ) :
    (line A t).toLinearMap.IsSymmetric :=
  (scalar_symmetric h _).sub (scalar_symmetric (self_one _) _)

theorem line_mean (d : Density σ) (A : Op N) (t : ℝ) :
    mean σ (line A t) = 2*t*mean σ A - t^2 := by
  rw [line,mean_sub,mean_scale,mean_scale,mean_one d.trace,mul_one]

theorem line_le (d : Density σ) (A : Op N) (t : ℝ) : mean σ (line A t) ≤ mean σ A ^ 2 := by
  rw [line_mean d]
  linarith only [sq_nonneg (t-mean σ A)]

def cov (σ A B : Op N) := mean σ (A*B) - mean σ A * mean σ B

theorem projected_line (σ : Op N) (hp : A*A=A) (hc : Commute A B) (t : ℝ) :
    mean σ (A*line B t*A) = 2*t*mean σ (A*B) - t^2*mean σ A := by
  have hh : A*B*A = A*B := by rw [mul_assoc,←hc.eq,←mul_assoc,hp]
  rw [line,mul_sub,sub_mul,GibbsSymmetry.mul_scalar,GibbsSymmetry.scalar_mul,
    GibbsSymmetry.mul_scalar,GibbsSymmetry.scalar_mul,mul_one,hp,hh,mean_sub,
    mean_scale,mean_scale]

theorem gain (d : Density σ) (ha : A*A=1) (hc : Commute A B) :
    mean σ (pinch (halfProject A) (line B (mean σ B + cov σ A B))
      (line B (mean σ B - cov σ A B))) = mean σ B ^ 2 + cov σ A B ^ 2 := by
  have h₁ := half_sq ha
  have h₂ : (1-halfProject A)*(1-halfProject A) = 1-halfProject A := by
    rw [sub_mul,one_mul,mul_sub,mul_one,h₁,sub_self,sub_zero]
  have he := half_commute hc
  rw [pinch,mean_add,projected_line σ h₁ he,projected_line σ h₂
    ((Commute.one_left B).sub_left he),sub_mul,one_mul,mean_sub,mean_sub,
    halfProject,GibbsSymmetry.scalar_mul,add_mul,one_mul,mean_scale,mean_scale,
    mean_add,mean_add,mean_one d.trace]
  unfold cov
  ring

end Squeezing.GraphEnergy.MeanField
