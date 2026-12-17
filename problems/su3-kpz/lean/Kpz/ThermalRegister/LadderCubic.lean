import Kpz.ThermalCurrent.VertexQuadraticAssembly
import Kpz.ThermalCurrent.VertexQuadraticAlphabet

/-!
# The cubic relation on a ladder of highest-root powers

On level j the two outer eigenvalues of W sum to one and have
product minus half the level Casimir up to a constant. The middle
eigenvalue is fixed. The resulting cubic identity reduces the
logarithmic derivative of the normalized vertex to a Lie generator.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent.Quadratic

open Sparse

variable {α τ : Type} [Fintype α] [DecidableEq α] [Fintype τ] [DecidableEq τ]
    {N d s n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}
    (P : Quadratic V α s h)

open ShortRoot

def shiftCas (h : ℝ) : ℂ := (h:ℂ)/2 * (h/2-1)

def shiftedCasimir := (1/2:ℂ) • P.K + shiftCas h • (1 : Mat α)

def Cubic : Prop :=
  P.W * (P.W * P.W) + (h/6:ℂ) • P.W =
    (1+h/6:ℂ) • (P.W * P.W) +
      auxHom α _ P.shiftedCasimir * (P.W - (h/6:ℂ) • 1)

def reducedCasimir := ((s:ℂ)^2)⁻¹ • P.shiftedCasimir

lemma reducedCasimir_eq :
    P.reducedCasimir = (1/2:ℂ) • cas (P.letter false) +
      (((s:ℂ)^2)⁻¹ * shiftCas h) • 1 := by
  simp only [reducedCasimir,shiftedCasimir,K,cas,letter,Bool.false_eq_true,ite_false,
    Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_smul,← Finset.smul_sum]
  rw [← inv_pow,sq ((s:ℂ)⁻¹)]
  module

lemma scaled_cube (hc : P.Cubic) :
    P.scaled false * (P.scaled false * P.scaled false) =
      auxHom α _ P.reducedCasimir * P.scaled false +
      (s:ℂ)⁻¹ • ((1+h/6:ℂ) • (P.scaled false * P.scaled false) -
        (h/6:ℂ) • ((s:ℂ)⁻¹ • P.scaled false + auxHom α _ P.reducedCasimir)) := by
  rw [Cubic] at hc
  simp only [scaled,Bool.false_eq_true,ite_false,reducedCasimir,map_smul,smul_add,
    Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,Matrix.smul_mul,sq] at hc ⊢
  linear_combination (norm := module) ((s:ℂ)⁻¹)^3 • hc

end Kpz.ThermalCurrent.Quadratic

namespace Kpz.ThermalCurrent.ShortRoot

open Quadratic

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}
    {A : Rep G (Fin n)}

lemma mode_cubic (j : ℕ) (h : ℝ) (i : Fin 3) :
    let z : ℂ := Chain.mode j h i
    z*(z*z) + h/6*z = (1+h/6)*(z*z) + ((1/2)*levelCas j h + shiftCas h)*(z-h/6) := by
  fin_cases i <;> norm_num [Chain.mode,shiftCas,levelCas] <;> ring

lemma Modes.cubic (M : Modes A V s h) :
    M.spin * (M.spin * M.spin) + (h/6:ℂ) • M.spin =
    (1+h/6:ℂ) • (M.spin * M.spin) +
    ((1/2:ℂ)*levelCas s h + shiftCas h) • (M.spin - (h/6:ℂ) • 1) := by
  have ext (X : PairM (Fin n) (Fin d)) : X = ∑ i, X * M.P.P i := by
    rw [← Finset.mul_sum,M.P.complete,mul_one]
  conv_lhs => rw [ext (_+_)]
  conv_rhs => rw [ext (_+_)]
  refine sum_congr rfl fun i _ => ?_
  simp only [Matrix.add_mul,Matrix.smul_mul,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_assoc,M.spin_right,Matrix.mul_smul,smul_smul,← add_smul]
  have he := mode_cubic s h (M.f i)
  simp only [smul_sub,smul_smul]
  linear_combination (norm := module) he • M.P.P i

namespace Ladder

variable (T : Ladder V h) (Q : Slices α T.base s)

lemma shifted_put (j : ℕ) :
    auxHom α (Fin d) (T.create Q).shiftedCasimir * (Q.tensor d).put j =
      ((1/2:ℂ)*levelCas j h + shiftCas h) • (Q.tensor d).put j := by
  have hs : cas (T.create Q).T = Q.diag (fun j => (levelCas j h:ℂ) • 1) := by
    change cas (Q.total T.A) = _
    rw [Q.casimir]
    simp only [A,T.size]
  rw [shiftedCasimir,K,hs,map_add,map_smul,map_smul,map_one,auxHom_apply,Q.tensor_diag]
  simp only [smul_kronecker,one_kronecker_one,Matrix.add_mul,Matrix.smul_mul,
    Matrix.one_mul,(Q.tensor d).diag_put,Matrix.mul_smul,Matrix.mul_one,smul_smul,add_smul]

theorem create_cubic : (T.create Q).Cubic := by
  have he (j : ℕ) : (T.create Q).W * (Q.tensor d).put j = (Q.tensor d).put j * T.W j := by
    rw [Quadratic.W,show (T.create Q).T = Q.total T.A from rfl,
      Q.tensor_spin,(Q.tensor d).diag_put]
  apply (Q.tensor d).ext_right
  intro j _
  simp only [Matrix.add_mul,Matrix.smul_mul,Matrix.mul_assoc,Matrix.sub_mul,
    Matrix.one_mul,he]
  have hp := congrArg (fun X => (Q.tensor d).put j * X) ((T.modes j).cubic)
  change (Q.tensor d).put j * (T.W j * (T.W j * T.W j) + _) = _ at hp
  simp only [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_one] at hp
  simp only [Matrix.mul_sub,Matrix.mul_smul,← Matrix.mul_assoc,he,T.shifted_put Q,Matrix.smul_mul]
  simp only [W,Matrix.mul_assoc,smul_sub] at hp ⊢
  linear_combination (norm := module) hp

theorem register_cubic (s : ℕ) : (T.register s).Cubic := T.create_cubic (T.slices s)

end Ladder
end Kpz.ThermalCurrent.ShortRoot
