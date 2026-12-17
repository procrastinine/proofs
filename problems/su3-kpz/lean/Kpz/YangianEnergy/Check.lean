import Kpz.YangianEnergy.Scalar
import Kpz.Yangian.Differentiated

/-!
# Derivatives of the checked scattering matrix

A tensor embedding may be chosen before differentiation. On three
sites the two embeddings then give the two factors in the checked
Sutherland equation.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Matrix.Norms.Operator

namespace Kpz.Yangian.RationalSquare

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} (Q : RationalSquare V)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : Two d →ₐ[ℂ] Mat ι)

def checked (u : ℝ) : Mat ι := φ (swapM * Q.R u)

lemma checked_zero : Q.checked φ 0 = 1 := by
  rw [checked, Q.regular, swapM_mul_swapM, map_one]

lemma checked_sum : Q.checked φ = fun u => ∑ j, Q.amplitude j u • φ (Q.S.P j) := by
  funext u
  change φ (swapM * (∑ j, Q.z u j • Q.S.P j)) = _
  rw [Finset.mul_sum, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, Q.S.swap, smul_smul, mul_comm, map_smul, amplitude]

theorem checked_smooth (n : ℕ) : ContDiff ℝ n (Q.checked φ) := by
  rw [Q.checked_sum]
  exact ContDiff.sum (f := fun j u => Q.amplitude j u • φ (Q.S.P j))
    fun j _ => (Q.amplitude_smooth j n).smul_const _

theorem checked_iterated (n : ℕ) (u : ℝ) :
    iteratedDeriv n (Q.checked φ) u =
      φ (Q.S.pair.op (fun j => iteratedDeriv n (Q.amplitude j) u)) := by
  have hs (j) (_ : j ∈ univ) : ContDiffAt ℝ (n : WithTop ℕ∞)
      (fun u => Q.amplitude j u • φ (Q.S.P j)) u :=
    ((Q.amplitude_smooth j n).smul_const _).contDiffAt
  rw [Q.checked_sum, iteratedDeriv_fun_sum (f := fun j u => Q.amplitude j u • φ (Q.S.P j)) hs]
  change _ = φ (∑ j, iteratedDeriv n (Q.amplitude j) u • Q.S.P j)
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [iteratedDeriv_smul_const (Q.amplitude_smooth j n).contDiffAt _, map_smul]

variable [NeZero d]

theorem checked_deriv (u : ℝ) : deriv (Q.checked φ) u = φ (swapM * deriv Q.R u) :=
  (map_deriv φ ((Q.labels.op_differentiable u).hasDerivAt.const_mul
    (swapM : Two d))).deriv

theorem checked_one : iteratedDeriv 1 (Q.checked φ) 0 = -Complex.I • φ Q.h8 := by
  rw [Q.checked_iterated, ← map_smul]
  congr 1
  change (∑ j, iteratedDeriv 1 (Q.amplitude j) 0 • Q.S.P j) =
    -Complex.I • (∑ j, (Q.level j : ℂ) • Q.S.P j)
  simp only [Q.amplitude_one, smul_sum, smul_smul]

omit [NeZero d] in
lemma h8_op : Q.h8 = Q.S.pair.op (fun j => (Q.level j : ℂ)) := rfl

theorem checked_two : iteratedDeriv 2 (Q.checked φ) 0 = -(φ Q.h8)^2 := by
  rw [Q.checked_iterated, ← map_pow, ← map_neg, Q.h8_op, sq, Q.S.pair.op_mul]
  simp only [Q.amplitude_two, sq, PairSpectrum.op, neg_smul, Finset.sum_neg_distrib]

theorem checked_three : iteratedDeriv 3 (Q.checked φ) 0 =
    Complex.I • ((φ Q.h8)^3 + φ (Q.S.bond Q.cubic)) := by
  rw [Q.checked_iterated, ← map_pow, ← map_add, ← map_smul,
    Q.h8_op, pow_succ, sq, Q.S.pair.op_mul, Q.S.pair.op_mul]
  congr 1
  change (∑ j, iteratedDeriv 3 (Q.amplitude j) 0 • Q.S.P j) =
    Complex.I • ((∑ j, ((Q.level j : ℂ) * Q.level j * Q.level j) • Q.S.P j) +
      ∑ j, (Q.cubic j : ℂ) • Q.S.P j)
  simp only [Q.amplitude_three, pow_succ, pow_zero, one_mul, mul_smul, add_smul,
    smul_add, sum_add_distrib, smul_sum]

end Kpz.Yangian.RationalSquare
