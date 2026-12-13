module

public import Mbl.Localization.Entanglement.MomentResponse
public import Mbl.LateTime.Derivative

/-!
# Matrix moments by integration over phase circles

For a Hermitian matrix on a torus, assume that its Laplacian is minus
itself and the sum of squares of its first partial derivatives is at
most V times the identity. Integration by parts in each coordinate
gives a recursion for every even trace moment.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Entanglement

open Matrix Finset MeasureTheory Mbl.LateTime
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology ComplexConjugate

namespace Moment

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

/-- Displacement in one phase coordinate, measured in radians. -/
def turn (j : I) (x : UnitAddTorus I) (t : ℝ) :=
  x + Pi.single j ((t / (2*Real.pi) : ℝ) : UnitAddCircle)

omit [Fintype I] in
@[simp] lemma turn_zero (j : I) (x : UnitAddTorus I) : turn j x 0 = x := by
  simp [turn]

/-- First and second coordinate derivatives, together with two pointwise
matrix identities needed for the moment bound. -/
structure Process (I K : Type*) [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (V : ℝ) where
  H : UnitAddTorus I → Matrix K K ℂ
  B : I → UnitAddTorus I → Matrix K K ℂ
  C : I → UnitAddTorus I → Matrix K K ℂ
  continuous : Continuous H
  first_continuous : ∀ j, Continuous (B j)
  second_continuous : ∀ j, Continuous (C j)
  hermitian : ∀ x, (H x).IsHermitian
  first_hermitian : ∀ j x, (B j x).IsHermitian
  first : ∀ j x, HasDerivAt (fun t => H (turn j x t)) (B j x) 0
  second : ∀ j x, HasDerivAt (fun t => B j (turn j x t)) (C j x) 0
  laplacian : ∀ x, ∑ j, C j x = - H x
  variance : ∀ x, ∑ j, B j x ^ 2 ≤ V • (1 : Matrix K K ℂ)

namespace Process

variable {V : ℝ} (P : Process I K V)

/-- Mean of the unnormalized even trace moment. -/
def meanMoment (k : ℕ) := ∫ x, moment (P.H x) k ∂haar I

lemma moment_continuous (k : ℕ) : Continuous (fun x => moment (P.H x) k) :=
  Complex.continuous_re.comp ((P.continuous.pow _).matrix_trace)

lemma moment_integrable (k : ℕ) : Integrable (fun x => moment (P.H x) k) (haar I) :=
  (P.moment_continuous k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma response_continuous (j : I) (k : ℕ) :
    Continuous (fun x => response (P.H x) (P.B j x) (P.C j x) k) := by
  have hh := P.continuous
  have hb := P.first_continuous j
  have hc := P.second_continuous j
  unfold response
  apply Continuous.matrix_trace
  fun_prop

lemma response_integrable (j : I) (k : ℕ) :
    Integrable (fun x => response (P.H x) (P.B j x) (P.C j x) k) (haar I) :=
  (P.response_continuous j k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Integrating a derivative on the phase circle gives zero. -/
theorem response_integral (j : I) (k : ℕ) :
    ∫ x, (response (P.H x) (P.B j x) (P.C j x) k).re ∂haar I = 0 := by
  refine (integral_re (P.response_integrable j k)).trans ?_
  have he := phase_integral_derivative j (fun x => trace (P.B j x * P.H x^(2*k+1)))
    (fun x => response (P.H x) (P.B j x) (P.C j x) k)
    ((P.first_continuous j).mul (P.continuous.pow _)).matrix_trace (P.response_continuous j k)
  have hd (x : UnitAddTorus I) : HasDerivAt
      (fun t => trace (P.B j (turn j x t) * P.H (turn j x t)^(2*k+1)))
      (response (P.H x) (P.B j x) (P.C j x) k) 0 := by
    have hf : HasDerivAt (fun t => P.H (turn j x t)) (P.B j (turn j x 0)) 0 := by
      rw [turn_zero]
      exact P.first j x
    simpa only [turn_zero] using response_deriv hf (P.second j x) k
  rw [he hd]
  rfl

/-- The moment recursion has coefficient `(2k+1)V`, with no radial
Gaussian conversion factor. -/
theorem recursion (k : ℕ) :
    P.meanMoment (k+1) ≤ (2*(k:ℝ)+1) * V * P.meanMoment k := by
  have hi (j : I) : Integrable
      (fun x => (response (P.H x) (P.B j x) (P.C j x) k).re) (haar I) :=
    (P.response_integrable j k).re
  have hneg : Integrable (fun x => -moment (P.H x) (k+1)) (haar I) :=
    (P.moment_integrable (k+1)).neg
  have hu := integral_mono
    (integrable_finsetSum univ (fun j _ => hi j))
    ((P.moment_integrable (k+1)).neg.add
      (((P.moment_integrable k).const_mul V).const_mul (2*(k:ℝ)+1)))
    (fun x => summed_response (P.hermitian x) (fun j => P.B j x) (fun j => P.C j x)
      (fun j => P.first_hermitian j x) (P.laplacian x) (P.variance x) k)
  simp only [Pi.add_apply, Pi.neg_apply] at hu
  rw [integral_finsetSum _ (fun j _ => hi j),
    integral_add hneg
      (((P.moment_integrable k).const_mul V).const_mul _),
    integral_neg, integral_const_mul, integral_const_mul] at hu
  simp only [P.response_integral, sum_const_zero] at hu
  unfold meanMoment
  linarith

lemma mean_zero : P.meanMoment 0 = Fintype.card K := by
  simp [meanMoment, moment, trace_one, Complex.natCast_re]

/-- Even trace moments in the Haar probability measure on the full torus. -/
theorem mean_bound (hv : 0 ≤ V) (q : ℕ) :
    P.meanMoment q ≤ (Fintype.card K : ℝ) * (2*(q : ℝ)*V)^q := by
  suffices ∀ k ≤ q, P.meanMoment k ≤ (Fintype.card K : ℝ) * (2*(q:ℝ)*V)^k from
    this q le_rfl
  intro k hk
  induction k with
  | zero => simp [P.mean_zero]
  | succ k ih =>
    have hc : 2*(k:ℝ)+1 ≤ 2*q := by
      exact_mod_cast (show 2*k+1 ≤ 2*q by omega)
    apply (P.recursion k).trans
    calc
      _ ≤ (2*(k : ℝ)+1) * V * ((Fintype.card K : ℝ) * (2*(q : ℝ)*V)^k) :=
        mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)
      _ ≤ 2*(q : ℝ) * V * ((Fintype.card K : ℝ) * (2*(q : ℝ)*V)^k) := by gcongr
      _ = _ := by rw [pow_succ]; ring

/-- An operator-norm moment bound with the dimension as prefactor. -/
theorem op_bound [Nonempty K] (hv : 0 ≤ V) (q : ℕ) :
    (∫ x, ‖P.H x‖^(2*q) ∂haar I) ≤ (Fintype.card K : ℝ) * (2*(q : ℝ)*V)^q := by
  refine le_trans ?_ (P.mean_bound hv q)
  exact integral_mono ((P.continuous.norm.pow _).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (P.moment_integrable q)
    (fun x => moment_dominates (P.hermitian x) q)

end Process

end Moment

end Mbl.Localization.Entanglement
