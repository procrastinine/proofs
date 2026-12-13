module

public import Squeezing.ExchangeStarJump
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.UniformSpace.Matrix
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

/-!
# The two-dimensional exchange Hamiltonian

A star at fixed charge has a two-dimensional invariant subspace.
After removing the trace, its Hamiltonian is a scalar multiple of
an involution. The two complementary spectral subspaces yield
the exact matrix exponential, including its scalar phase.
-/

noncomputable section
namespace Squeezing.ExchangeStar.Rabi
open Complex (I)
open scoped Matrix.Norms.Operator

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

def mix (r : ℝ) := Real.sqrt (1-r^2)
def gap (r z : ℝ) := Ω - 2*r*z
def L (r z : ℝ) := Real.sqrt (Ω^2-4*Ω*r*z+4*z^2)

def H (r z : ℝ) : Mat :=
  !![0,(z*mix r:ℝ); (z*mix r:ℝ),(gap r z:ℝ)]

def U (r u z : ℝ) : Mat :=
  NormedSpace.exp ((-I*(u:ℂ)) • H r z)

def α (r z : ℝ) := gap r z / L r z
def τ (r z : ℝ) := 2*z*mix r / L r z

def axis (r z : ℝ) : Mat := !![-(α r z:ℂ),(τ r z:ℂ); (τ r z:ℂ),(α r z:ℂ)]

def phase (r u z : ℝ) := Complex.exp (-I*(u:ℂ)*(gap r z:ℂ)/2)

def X (r u z : ℝ) := Real.cos (u*L r z/2)
def Y (r u z : ℝ) := Real.sin (u*L r z/2)

def block (r u z : ℝ) : Mat :=
  !![(X r u z:ℂ)+I*(α r z:ℂ)*(Y r u z:ℂ),-I*(τ r z:ℂ)*(Y r u z:ℂ);
     -I*(τ r z:ℂ)*(Y r u z:ℂ),(X r u z:ℂ)-I*(α r z:ℂ)*(Y r u z:ℂ)]

theorem mix_sq {r : ℝ} (hr : |r| ≤ 1) : mix r^2 = 1-r^2 := by
  exact Real.sq_sqrt (by nlinarith [sq_abs r,pow_le_pow_left₀ (abs_nonneg r) hr 2])

theorem L_pos {r : ℝ} (hr : |r| < 1) (z : ℝ) : 0 < L r z := by
  have hp : 0 < 1-r^2 := by nlinarith [sq_abs r,pow_lt_pow_left₀ hr (abs_nonneg r) (by decide : 2 ≠ 0)]
  have ho := omega_pos
  unfold L
  rw [show Ω^2-4*Ω*r*z+4*z^2 = Ω^2*(1-r^2) + (Ω*r-2*z)^2 by ring]
  positivity

theorem L_sq {r : ℝ} (hr : |r| ≤ 1) (z : ℝ) : L r z^2 = Ω^2-4*Ω*r*z+4*z^2 := by
  have hp : 0 ≤ 1-r^2 := by rw [← mix_sq hr]; positivity
  apply Real.sq_sqrt
  rw [show Ω^2-4*Ω*r*z+4*z^2 = Ω^2*(1-r^2) + (Ω*r-2*z)^2 by ring]
  positivity

theorem unit {r : ℝ} (hr : |r| < 1) (z : ℝ) : α r z^2 + τ r z^2 = 1 := by
  have hp := L_pos hr z
  unfold α τ gap
  field_simp
  rw [L_sq hr.le,mix_sq hr.le]
  ring

theorem axis_sq {r : ℝ} (hr : |r| < 1) (z : ℝ) : axis r z * axis r z = 1 := by
  have h : (α r z:ℂ)^2+(τ r z:ℂ)^2=1 := by exact_mod_cast unit hr z
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [axis,Matrix.mul_apply,Fin.sum_univ_two] <;>
    first | solve | ring | linear_combination (norm := ring) h

theorem H_decomp {r : ℝ} (hr : |r| < 1) (z : ℝ) :
    H r z = ((gap r z:ℂ)/2) • (1:Mat) + ((L r z:ℂ)/2) • axis r z := by
  have hp : (L r z:ℂ) ≠ 0 := by exact_mod_cast (L_pos hr z).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H,axis,α,τ] <;> field_simp <;> ring

private theorem exp_eigen {M P : Mat} {t : ℂ} (h : M*P = t • P) :
    NormedSpace.exp M * P = Complex.exp t • P := by
  have hs : SemiconjBy P (algebraMap ℂ Mat t) M := by
    rw [SemiconjBy,Algebra.algebraMap_eq_smul_one,Matrix.mul_smul,mul_one,h]
  have ht := hs.exp_right.eq.symm
  rwa [← NormedSpace.algebraMap_exp_comm,← Complex.exp_eq_exp_ℂ,
    Algebra.algebraMap_eq_smul_one,Matrix.mul_smul,mul_one] at ht

private theorem exp_scalar (t : ℂ) : NormedSpace.exp (t • (1:Mat)) =
    Complex.exp t • (1:Mat) := by
  simpa only [mul_one] using exp_eigen (P := (1:Mat)) (M := t • (1:Mat)) (t := t) (by simp)

private theorem exp_axis (M : Mat) (hm : M*M = 1) (t : ℝ) :
    NormedSpace.exp ((-(t:ℂ)*I) • M) =
      (Real.cos t:ℂ) • (1:Mat) - ((Real.sin t:ℂ)*I) • M := by
  let A := (-(t:ℂ)*I) • M
  have hp : A*(1+M) = (-(t:ℂ)*I) • (1+M) := by
    rw [show A = _ from rfl,Matrix.smul_mul,mul_add,mul_one,hm,add_comm]
  have hm' : A*(1-M) = ((t:ℂ)*I) • (1-M) := by
    unfold A
    rw [Matrix.smul_mul,mul_sub,mul_one,hm,neg_mul,neg_smul,←smul_neg,neg_sub]
  have h := congrArg₂ (·+·) (exp_eigen hp) (exp_eigen hm')
  rw [← mul_add,show (1:Mat)+M+(1-M) = 1+1 by abel,mul_add,mul_one,
    Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,
    ←Complex.ofReal_cos,←Complex.ofReal_sin] at h
  ext i j
  have hh := congrArg (fun v : Mat => v i j) h
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] at hh ⊢
  unfold A at hh
  linear_combination (norm := ring) hh/2

theorem closed {r : ℝ} (hr : |r| < 1) (u z : ℝ) :
    U r u z = phase r u z • block r u z := by
  rw [U,H_decomp hr,smul_add,smul_smul,smul_smul,
    show -I*(u:ℂ)*((L r z:ℂ)/2) = -((u*L r z/2:ℝ):ℂ)*I by push_cast; ring,
    show -I*(u:ℂ)*((gap r z:ℂ)/2) = -I*(u:ℂ)*(gap r z:ℂ)/2 by ring,
    Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _),
    exp_scalar,Matrix.smul_mul,one_mul,
    exp_axis _ (axis_sq hr z)]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block,X,Y,axis] <;> ring

end Squeezing.ExchangeStar.Rabi
