module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Stability of spins under Hamiltonian evolution

A spin has little motion if it is close to a conserved observable. For a
copy constructed on an isolated interval, the interaction across the ends
can break conservation. A second approximation, supported strictly inside
the interval, controls the commutator with this interaction. All estimates
are in the C*-norm and are independent of the dimension.
-/

@[expose] public section

noncomputable section

namespace Mbl.Memory

open NormedSpace

variable {A : Type*} [CStarAlgebra A]

/-- The positive-time exponential in the Heisenberg evolution. -/
def propagator (H : A) (t : ℝ) : A := exp (t • (Complex.I • H))

/-- Evolution with possibly different Hamiltonians on the two sides. -/
def mixedOrbit (H K X : A) (t : ℝ) : A :=
  propagator H t * X * star (propagator K t)

/-- Heisenberg evolution of an observable under a bounded Hamiltonian. -/
def orbit (H X : A) : ℝ → A := mixedOrbit H H X

variable {H K : A}

theorem star_propagator (hH : IsSelfAdjoint H) (t : ℝ) :
    star (propagator H t) = exp (t • -(Complex.I • H)) := by
  rw [propagator, star_exp, star_smul, star_trivial, star_smul, hH.star_eq,
    Complex.star_def, Complex.conj_I, neg_smul]

theorem propagator_unitary (hH : IsSelfAdjoint H) (t : ℝ) :
    propagator H t ∈ unitary A := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  apply exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff, star_smul, star_trivial, star_smul, hH.star_eq,
    Complex.star_def, Complex.conj_I, neg_smul, smul_neg]

@[simp] theorem propagator_zero (H : A) : propagator H 0 = 1 := by
  simp [propagator]

@[simp] theorem mixedOrbit_zero (H K X : A) : mixedOrbit H K X 0 = X := by
  simp [mixedOrbit]

@[simp] theorem orbit_zero (H X : A) : orbit H X 0 = X := mixedOrbit_zero H H X

theorem mixedOrbit_norm (hH : IsSelfAdjoint H) (hK : IsSelfAdjoint K) (X : A) (t : ℝ) :
    ‖mixedOrbit H K X t‖ = ‖X‖ := by
  rw [mixedOrbit, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem (propagator_unitary hK t)),
    CStarRing.norm_mem_unitary_mul _ (propagator_unitary hH t)]

theorem orbit_norm (hH : IsSelfAdjoint H) (X : A) (t : ℝ) :
    ‖orbit H X t‖ = ‖X‖ := mixedOrbit_norm hH hH X t

theorem orbit_sub (H X Y : A) (t : ℝ) :
    orbit H (X - Y) t = orbit H X t - orbit H Y t := by
  simp only [orbit, mixedOrbit, mul_sub, sub_mul]

theorem orbit_sub_norm (hH : IsSelfAdjoint H) (X Y : A) (t : ℝ) :
    ‖orbit H X t - orbit H Y t‖ = ‖X - Y‖ := by
  rw [← orbit_sub, orbit_norm hH]

/-- The derivative of the mixed evolution is the mixed evolution of the
Sylvester difference multiplied by the imaginary unit. -/
theorem mixedOrbit_hasDerivAt (hK : IsSelfAdjoint K) (H X : A) (t : ℝ) :
    HasDerivAt (mixedOrbit H K X)
      (mixedOrbit H K (Complex.I • (H * X - X * K)) t) t := by
  have dL : HasDerivAt (propagator H) (propagator H t * (Complex.I • H)) t :=
    hasDerivAt_exp_smul_const (Complex.I • H) t
  have dR : HasDerivAt (fun u => star (propagator K u))
      (-(Complex.I • K) * star (propagator K t)) t := by
    simp only [star_propagator hK]
    exact hasDerivAt_exp_smul_const' (-(Complex.I • K)) t
  have d := (dL.mul_const X).mul dR
  unfold mixedOrbit
  convert d using 1
  simp only [smul_sub, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, neg_mul,
    mul_neg, mul_assoc]
  rw [sub_eq_add_neg]

/-- A commutator or mixed Sylvester difference bounds the change for
all real times, including negative times. -/
theorem mixedOrbit_motion (hH : IsSelfAdjoint H) (hK : IsSelfAdjoint K) (X : A) (t : ℝ) :
    ‖mixedOrbit H K X t - X‖ ≤ |t| * ‖H * X - X * K‖ := by
  have bound (u : ℝ) :
      ‖mixedOrbit H K (Complex.I • (H * X - X * K)) u‖ ≤ ‖H * X - X * K‖ := by
    rw [mixedOrbit_norm hH hK, norm_smul, Complex.norm_I, one_mul]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.univ) (f := mixedOrbit H K X)
    (f' := mixedOrbit H K (Complex.I • (H * X - X * K)))
    (fun u _ => (mixedOrbit_hasDerivAt hK H X u).hasDerivWithinAt)
    (fun u _ => bound u) (convex_univ) (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
  simpa only [mixedOrbit_zero, sub_zero, Real.norm_eq_abs, mul_comm] using h

theorem orbit_motion (hH : IsSelfAdjoint H) (X : A) (t : ℝ) :
    ‖orbit H X t - X‖ ≤ |t| * ‖H * X - X * H‖ :=
  mixedOrbit_motion hH hH X t

theorem orbit_eq_of_commute (hH : IsSelfAdjoint H) {X : A} (h : Commute H X) (t : ℝ) :
    orbit H X t = X := by
  have bound := orbit_motion hH X t
  rw [h.eq, sub_self, norm_zero, mul_zero] at bound
  exact sub_eq_zero.mp (norm_le_zero_iff.mp bound)

/-- Dimension-free bound for two different Hamiltonians with an
approximately intertwining operator. -/
theorem mixedOrbit_motion_le (hH : IsSelfAdjoint H) (hK : IsSelfAdjoint K)
    (X Q : A) (t : ℝ) :
    ‖mixedOrbit H K X t - X‖ ≤ 2 * ‖X - Q‖ + |t| * ‖H * Q - Q * K‖ := by
  have eq : mixedOrbit H K X t - mixedOrbit H K Q t = mixedOrbit H K (X - Q) t := by
    simp only [mixedOrbit, mul_sub, sub_mul]
  calc
    _ ≤ ‖mixedOrbit H K X t - mixedOrbit H K Q t‖ +
          ‖mixedOrbit H K Q t - X‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖X - Q‖ + (‖mixedOrbit H K Q t - Q‖ + ‖Q - X‖) := by
      rw [eq, mixedOrbit_norm hH hK]
      exact add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _
    _ ≤ _ := by
      rw [norm_sub_rev Q X]
      linarith [mixedOrbit_motion hH hK Q t]

/-- A nearby almost conserved observable bounds spin motion at every time. -/
theorem motion_le (hH : IsSelfAdjoint H) (X Q : A) (t : ℝ) :
    ‖orbit H X t - X‖ ≤ 2 * ‖X - Q‖ + |t| * ‖H * Q - Q * H‖ :=
  mixedOrbit_motion_le hH hH X Q t

/-- Exact conservation of the copy removes all time dependence. -/
theorem all_time_motion (hH : IsSelfAdjoint H) (X : A) {Q : A} (hQ : Commute H Q)
    (t : ℝ) : ‖orbit H X t - X‖ ≤ 2 * ‖X - Q‖ := by
  simpa only [hQ.eq, sub_self, norm_zero, mul_zero, add_zero] using motion_le hH X Q t

end Mbl.Memory

