import Kpz.ThermalTransport.LogMean
import Kpz.LaxFamily.ChargeConj
import Kpz.ThermalCorrected.GibbsStability
import Kpz.ThermalTransport.DetailedBalance

/-!
# Energy differences in a finite Gibbs state

If multiplication of each entry in an energy basis by a scalar function
of the energy difference takes X to Y, the two expectations of X*Y and
YX* differ only by the Gibbs weight on the initial or final energy.
We use this for the time evolution and for its generator.
-/

noncomputable section

open Matrix Finset MeasureTheory Filter Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Singlet
open Kpz.ThermalState
open Kpz.Yangian (One Two)
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate ENNReal

namespace Kpz.ThermalTransport.SumRule

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {H U : Matrix ι ι ℂ} {E : ι → ℝ}

def basis (U X : Matrix ι ι ℂ) := Uᴴ * X * U

def bracket (X Y : Matrix ι ι ℂ) := X*Y-Y*X

lemma basis_mul (hu : U * Uᴴ = 1) (X Y : Matrix ι ι ℂ) :
    basis U (X*Y) = basis U X * basis U Y := by
  simp only [basis,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U Uᴴ,hu,Matrix.one_mul]

omit [DecidableEq ι] in
lemma basis_star (U X : Matrix ι ι ℂ) : basis U Xᴴ = (basis U X)ᴴ := by
  simp only [basis,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

lemma energy_trace (X : Matrix ι ι ℂ) (d : ι → ℂ) :
    trace (U*diagonal d*Uᴴ*X) = ∑ i, d i * basis U X i i := by
  rw [Matrix.mul_assoc,Matrix.mul_assoc U,Matrix.trace_mul_comm,Matrix.mul_assoc]
  simp only [trace,diag_apply,diagonal_mul,basis]

lemma input_pair (hu : U*Uᴴ = 1) (X Y : Matrix ι ι ℂ) (d : ι → ℂ)
    (f : ι → ι → ℂ) (he : ∀ i j, basis U Y i j = f i j * basis U X i j) :
    trace (U*diagonal d*Uᴴ*(Xᴴ*Y)) =
      ∑ i, ∑ j, (‖basis U X i j‖^2 : ℝ) * d j * f i j := by
  rw [energy_trace,basis_mul hu,basis_star,Finset.sum_comm]
  simp only [Matrix.mul_apply,conjTranspose_apply,Finset.mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [he,Complex.sq_norm,← Complex.mul_conj,Complex.star_def]
  ring

lemma output_pair (hu : U*Uᴴ = 1) (X Y : Matrix ι ι ℂ) (d : ι → ℂ)
    (f : ι → ι → ℂ) (he : ∀ i j, basis U Y i j = f i j * basis U X i j) :
    trace (U*diagonal d*Uᴴ*(Y*Xᴴ)) =
      ∑ i, ∑ j, (‖basis U X i j‖^2 : ℝ) * d i * f i j := by
  rw [energy_trace,basis_mul hu,basis_star]
  simp only [Matrix.mul_apply,conjTranspose_apply,Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [he,Complex.sq_norm,← Complex.mul_conj,Complex.star_def]
  ring

lemma basis_diag (hu : Uᴴ*U = 1) (d : ι → ℂ) :
    basis U (U * diagonal d * Uᴴ) = diagonal d := by
  rw [basis,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul,
    Matrix.mul_assoc,hu,Matrix.mul_one]

lemma basis_bracket (hu : Uᴴ*U = 1) (hh : H = U*diagonal (fun i => (E i:ℂ))*Uᴴ)
    (X : Matrix ι ι ℂ) (i j : ι) :
    basis U (bracket H X) i j = ((E i - E j : ℝ) : ℂ) * basis U X i j := by
  have h : basis U (bracket H X) = basis U H * basis U X - basis U X * basis U H := by
    rw [← basis_mul (mul_eq_one_comm.mp hu),← basis_mul (mul_eq_one_comm.mp hu)]
    simp only [basis,bracket,Matrix.mul_sub,Matrix.sub_mul]
  rw [h,hh,basis_diag hu,Matrix.sub_apply,diagonal_mul,mul_diagonal,Complex.ofReal_sub]
  ring

lemma basis_time (hu : Uᴴ*U = 1) (hh : H = U*diagonal (fun i => (E i:ℂ))*Uᴴ)
    (X : Matrix ι ι ℂ) (t : ℝ) (i j : ι) :
    basis U (evo H t X) i j = Complex.exp ((t:ℂ)*((E i - E j : ℝ) : ℂ)*Complex.I) *
      basis U X i j := by
  have hv : U*Uᴴ = 1 := mul_eq_one_comm.mp hu
  rw [evo,hh,← expI_conj hv,← expI_conj hv,expI_diagonal,expI_diagonal,
    basis_mul hv,basis_mul hv,basis_diag hu,basis_diag hu,mul_diagonal,diagonal_mul]
  rw [mul_right_comm,← Complex.exp_add,Complex.ofReal_neg,Complex.ofReal_sub]
  congr 2
  ring

end Kpz.ThermalTransport.SumRule
