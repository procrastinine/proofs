import Kpz.YangianCorrected.FormalParameter

/-!
# The rational two-variable exchange relation

We take one coefficient of the Laurent series algebra from the mixed
exchange relation. The resulting identity uses only neighbouring
coefficients and allows coincident asymptotic directions of the two
spectral variables.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
namespace Fundamental

open Axis Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type*} [Ring A]

namespace Parameter
open HahnSeries

def read (m : ℕ) (X : Block (Laurent A)) : Block A :=
  Matrix.of fun i k => (X i k).coeff m

theorem read_sub (m : ℕ) (X Y : Block (Laurent A)) :
    read m (X-Y) = read m X - read m Y := by
  ext i k
  simp [read]

theorem read_two (m : ℕ) (X : Block (Laurent A)) :
    read m (2*X) = 2*read m X := by
  rw [two_mul,two_mul]
  ext i k
  simp [read]

theorem read_shift (m : ℕ) (X : Block (Laurent A)) :
    read m (scalar variableU * X) = read (m+1) X := by
  ext i k
  simp only [read,Matrix.of_apply,scalar_mul,variableU,coeff_single_mul,one_mul]
  simp

theorem read_series (m : ℕ) (M : ℕ → Block A) :
    read m (scalar (generate M)) = scalar (M m) := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [read,scalar,coeff_generate]

variable [Algebra ℂ A]

theorem read_left (m : ℕ) (X : Block A) (Y : Block (Laurent A)) :
    read m (const.mapMatrix X * Y) = X * read m Y := by
  ext i k
  simp [read,Matrix.mul_apply,Fin.sum_univ_two,const_def]

theorem read_right (m : ℕ) (X : Block A) (Y : Block (Laurent A)) :
    read m (Y * const.mapMatrix X) = read m Y * X := by
  ext i k
  simp [read,Matrix.mul_apply,Fin.sum_univ_two,const_def,coeff_mul_single]

end Parameter

open Parameter
variable [Algebra ℂ A] {q j : Triple A} {M : ℕ → Block A}

def first (X : Block A) : Block (Block A) := scalar X
def other (X : Block A) : Block (Block A) := embed.mapMatrix X

omit [Algebra ℂ A] in
theorem split_exchange {D P M N X : A} (hd : Central D)
    (h : X * (N - M * (D+2*P)) = (N - (D+2*P)*M)*X) :
    X*N-D*(X*M)-2*(X*M*P) = N*X-D*(M*X)-2*(P*(M*X)) := by
  linear_combination (norm := noncomm_ring) h + X * (Eq.symm (hd M)) - hd X * M

theorem Solution.rtt (hm : Solution q j M) (m n : ℕ) :
    first (M m) * other (M (n+1)) - first (M (m+1)) * other (M n) -
      2 * (first (M m) * other (M n) * swap) =
    other (M (n+1)) * first (M m) - other (M n) * first (M (m+1)) -
      2 * (swap * (other (M n) * first (M m))) := by
  have hh := hm.mixed (φ:=const (A:=Block A)) (u:=variableU) (d:=generate M) centralU (generator_spin hm.toIntertwiner)
    (generator_level hm.toIntertwiner) n
  have he := congrArg (read (A:=Block A) m) (split_exchange (D:=scalar variableU) (P:=const.mapMatrix swap)
    (M:=second const M n) (N:=second const M (n+1)) (X:=scalar (generate M)) centralU.lift hh)
  simp only [read_sub,read_two,read_shift,second,Function.comp_apply,read_left,read_right,
    read_series] at he
  exact he

end Fundamental
end Kpz.Yangian.Corrected
