module

public import Mbl.LateTime.Frobenius
public import Mbl.LateTime.Smooth

/-!
# Measuring the squared commutator in a state

In energy coordinates, conjugation by a diagonal matrix of independent
phases contains the actual orbit as a one-parameter family. Every
matrix entry of the commutator and its square is smooth in the angles.
-/

@[expose] public section
noncomputable section

open Matrix Finset UnitAddTorus
open scoped Matrix.Norms.L2Operator

namespace Mbl.LateTime

open Memory

variable {ι κ : Type*}

@[simp] lemma phaseValue_cancel (x : UnitAddCircle) : star (phaseValue x) * phaseValue x = 1 := by
  rw [Complex.star_def, Complex.conj_mul', norm_phaseValue]
  simp

variable [Fintype ι] [DecidableEq ι] {E : ι → ℝ} {H U : Matrix ι ι ℂ}

def phaseMatrix (x : UnitAddTorus ι) := diagonal (fun i => phaseValue (x i))

lemma phaseMatrix_unitary (x : UnitAddTorus ι) : phaseMatrix x ∈ unitary (Matrix ι ι ℂ) := by
  rw [Unitary.mem_iff, phaseMatrix, star_diag, diagonal_mul_diagonal, diagonal_mul_diagonal]
  simp only [phaseValue_cancel, mul_comm _ (star _), diagonal_one, and_self]

lemma phaseMatrix_difference (x y : UnitAddTorus ι) :
    frobeniusNorm (phaseMatrix x - phaseMatrix y)^2 = chordSq x y := by
  rw [phaseMatrix, phaseMatrix, diagonal_sub, frobenius_diagonal]
  rfl

def phaseConjugate (A : Matrix ι ι ℂ) (x : UnitAddTorus ι) := coords (phaseMatrix x) A

lemma phaseConjugate_entry (A : Matrix ι ι ℂ) (x : UnitAddTorus ι) (i j : ι) :
    phaseConjugate A x i j = star (phaseValue (x i)) * A i j * phaseValue (x j) := by
  rw [phaseConjugate, coords, phaseMatrix, star_diag, mul_diagonal, diagonal_mul]

lemma phaseConjugate_orbit (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (A : Matrix ι ι ℂ) (t : ℝ) :
    phaseConjugate (coords U A) (phases E t) = coords U (Memory.orbit H A t) := by
  ext i j
  rw [phaseConjugate_entry, phaseValue_phases, phaseValue_phases, coords_orbit_apply hU hE,
    phase, phase, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, mul_right_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

lemma phaseConjugate_invariant {s : ι → κ} {A : Matrix ι ι ℂ}
    (hA : ∀ i j, A i j ≠ 0 → s i = s j) : ShiftInvariant s (phaseConjugate A) := by
  intro x u
  ext i j
  simp only [phaseConjugate_entry, shift, phaseValue_add, star_mul]
  by_cases ha : A i j = 0
  · simp [ha]
  rw [hA i j ha]
  calc
    _ = star (phaseValue (u (s j))) * phaseValue (u (s j)) *
        (star (phaseValue (x i)) * A i j * phaseValue (x j)) := by ring
    _ = _ := by rw [phaseValue_cancel, one_mul]

def stateExpectation (ρ X : Matrix ι ι ℂ) : ℝ := (ρ * X).trace.re

def phaseMeasurement (ρ A B : Matrix ι ι ℂ) (x : UnitAddTorus ι) : ℝ :=
  stateExpectation ρ (speedSq (phaseConjugate A x) B)

lemma phaseMeasurement_orbit (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (ρ A B : Matrix ι ι ℂ) (t : ℝ) :
    phaseMeasurement (coords U ρ) (coords U A) (coords U B) (phases E t) =
      stateExpectation ρ (commutatorSquare H A B t) := by
  rw [phaseMeasurement, phaseConjugate_orbit hU hE]
  simp only [stateExpectation, speedSq, commutator, commutatorSquare, ← coords_mul hU,
    ← coords_sub, ← coords_star, coords_trace hU]

lemma phaseMeasurement_invariant {s : ι → κ} {A : Matrix ι ι ℂ}
    (hA : ∀ i j, A i j ≠ 0 → s i = s j) (ρ B : Matrix ι ι ℂ) :
    ShiftInvariant s (phaseMeasurement ρ A B) := by
  intro x u
  rw [phaseMeasurement, phaseConjugate_invariant hA x u, phaseMeasurement]

def SmoothEntries (F : UnitAddTorus ι → Matrix ι ι ℂ) : Prop :=
  ∀ i j, SmoothPhase (fun x => F x i j)

namespace SmoothEntries

variable {F G : UnitAddTorus ι → Matrix ι ι ℂ}

omit [DecidableEq ι] in
lemma const (A : Matrix ι ι ℂ) : SmoothEntries (fun _ => A) :=
  fun i j => SmoothPhase.const (A i j)

omit [DecidableEq ι] in
lemma mul (hF : SmoothEntries F) (hG : SmoothEntries G) : SmoothEntries (fun x => F x * G x) := by
  intro i j
  simp_rw [Matrix.mul_apply]
  exact SmoothPhase.sum univ (fun k => (hF i k).mul (hG k j))

omit [DecidableEq ι] in
lemma sub (hF : SmoothEntries F) (hG : SmoothEntries G) : SmoothEntries (fun x => F x - G x) :=
  fun i j => (hF i j).sub (hG i j)

omit [DecidableEq ι] in
lemma adjoint (hF : SmoothEntries F) : SmoothEntries (fun x => star (F x)) :=
  fun i j => (hF j i).adjoint

omit [DecidableEq ι] in
lemma trace (hF : SmoothEntries F) : SmoothPhase (fun x => (F x).trace) :=
  SmoothPhase.sum univ fun i => hF i i

lemma conjugated (A : Matrix ι ι ℂ) : SmoothEntries (phaseConjugate A) := by
  intro i j
  simp_rw [phaseConjugate_entry]
  exact ((SmoothPhase.coordinate i).adjoint.mul (SmoothPhase.const (A i j))).mul
    (SmoothPhase.coordinate j)

end SmoothEntries

theorem phaseMeasurement_gradient (ρ A B : Matrix ι ι ℂ) :
    ∃ g, PhaseGradient (phaseMeasurement ρ A B) g := by
  have ha := SmoothEntries.conjugated A
  have hb := SmoothEntries.const B
  have hc := (ha.mul hb).sub (hb.mul ha)
  exact ((SmoothEntries.const ρ).mul (hc.adjoint.mul hc)).trace.real

end Mbl.LateTime
