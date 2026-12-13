module

public import Monitored.Distinguish

/-!
# Adaptive measurements on the remaining sites of a pure state

The branch index is a product of the single-site outcome sets. A
measurement in an orthonormal basis of the first site determines
which local measurement tree is used for the rest. The same tree acts
on all components of every input vector, including the error in a
rank-one approximation chosen before the measurements.
-/

@[expose] public section
noncomputable section

open Finset Matrix
open scoped Matrix

namespace Monitored.Local

variable {I R : Type} [Fintype I] [DecidableEq I]

inductive Protocol (I : Type) [Fintype I] [DecidableEq I] : Type → Type 1
  | stop : Protocol I Unit
  | step {S : Type} [Fintype S] (U : Matrix.unitaryGroup I ℂ) (next : I → Protocol I S) :
      Protocol I (I × S)

def Protocol.run : {R : Type} → Protocol I R → (R → ℂ) → (R → ℂ)
  | _, .stop, f => f
  | _, @Protocol.step _ _ _ _ _ U next, f => fun (i,s) =>
      (next i).run (fun t => ∑ l, f (l,t) * U.val l i) s

theorem Protocol.complete (P : Protocol I R) [fr : Fintype R] (f : R → ℂ) :
    ∑ r, Complex.normSq (P.run f r) = ∑ r, Complex.normSq (f r) := by
  induction P generalizing fr with
  | stop => rfl
  | @step S fs U next ih =>
    classical
    rw [Subsingleton.elim fr (instFintypeProd I S)]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Protocol.run, ih]
    exact rotate_mass (Matrix.of fun t l => f (l,t)) U

variable {J K : Type*}

def total [Fintype J] [Fintype R] (A : J → R → ℂ) : ℝ :=
  ∑ r, ∑ j, Complex.normSq (A j r)

def flatten {S : Type} (A : J → I × S → ℂ) : Matrix (S × J) I ℂ :=
  Matrix.of fun t l => A t.2 (l, t.1)

omit [Fintype I] [DecidableEq I] in
theorem flatten_mass {S : Type} [Fintype I] [Fintype S] [Fintype J]
    (A : J → I × S → ℂ) : mass (flatten A) = total A := by
  simp only [mass, flatten, Matrix.of_apply, total, Fintype.sum_prod_type]

theorem step_mass {S : Type} [Fintype S] [Fintype J]
    (A : J → I × S → ℂ) (U : Matrix.unitaryGroup I ℂ) (i : I) :
    colMass (flatten A * U.val) i = total (fun j s => ∑ l, A j (l,s) * U.val l i) := by
  simp only [colMass, total, Fintype.sum_prod_type, flatten, Matrix.of_apply, Matrix.mul_apply]

variable [Nonempty I]

theorem balance [fr : Fintype R] [Fintype J] [Fintype K] (shape : Protocol I R)
    (A : J → R → ℂ) (B : K → R → ℂ) {p : ℝ} (h : total A = p * total B) :
    ∃ P : Protocol I R, ∀ r, ∑ j, Complex.normSq (P.run (A j) r) =
      p * ∑ k, Complex.normSq (P.run (B k) r) := by
  induction shape generalizing fr with
  | stop =>
    refine ⟨.stop, fun r => ?_⟩
    cases r
    simpa only [total, Fintype.sum_unique, Protocol.run] using h
  | @step S fs U next ih =>
    classical
    rw [Subsingleton.elim fr (instFintypeProd I S)] at h
    obtain ⟨V, hv⟩ := keep_ratio (flatten A) (flatten B)
      (p := p) (by rw [flatten_mass, flatten_mass, h])
    simp only [step_mass] at hv
    choose P hp using fun i => ih i (fun j s => ∑ l, A j (l,s) * V.val l i)
      (fun k s => ∑ l, B k (l,s) * V.val l i) (hv i)
    exact ⟨.step V P, fun (i,s) => hp i s⟩

variable {B : Type*} [Fintype B] [Fintype R]

def Protocol.measure (P : Protocol I R) (M : R → Matrix B I ℂ) (r : R) : Matrix B I ℂ :=
  Matrix.of fun b j => P.run (fun s => M s b j) r

omit [Nonempty I] [Fintype B] in
theorem Protocol.preserves (P : Protocol I R) (M : R → Matrix B I ℂ) (S : Finset B) (j : I) :
    ∑ r, selected (P.measure M r) S j = ∑ r, selected (M r) S j := by
  unfold selected
  rw [sum_comm, sum_comm (s := univ) (t := S) (f := fun r b => Complex.normSq (M r b j))]
  exact sum_congr rfl fun b _ => P.complete (fun s => M s b j)

omit [Nonempty I] in
theorem Protocol.preserves_mass (P : Protocol I R) (M : R → Matrix B I ℂ) :
    ∑ r, mass (P.measure M r) = ∑ r, mass (M r) := by
  change ∑ r, ∑ j, selected (P.measure M r) univ j = ∑ r, ∑ j, selected (M r) univ j
  rw [sum_comm, sum_comm (f := fun r j => selected (M r) univ j)]
  exact sum_congr rfl fun j _ => P.preserves M univ j

theorem measured_ratio (shape : Protocol I R) (M : R → Matrix B I ℂ) (j : I)
    {p : ℝ} (h : ∑ r, colMass (M r) j = p * ∑ r, mass (M r)) :
    ∃ P : Protocol I R, ∀ r, colMass (P.measure M r) j = p * mass (P.measure M r) := by
  obtain ⟨P,hP⟩ := balance shape (fun b r => M r b j) (fun a : I × B => fun r => M r a.2 a.1)
    (p := p) (by simpa only [mass, colMass, total, Fintype.sum_prod_type] using h)
  refine ⟨P, fun r => ?_⟩
  simpa only [Fintype.sum_prod_type, mass, colMass, Protocol.measure, Matrix.of_apply] using hP r

section Ordered

variable {D : Type} [Fintype D] [LinearOrder D] [Nonempty D] [LinearOrder B]

def localized (P : Protocol D R) (M : R → Matrix B D ℂ) : ℝ :=
  ∑ r, √(mass (wedge (P.measure M r)))

theorem adaptive_test (shape : Protocol D R) (M : R → Matrix B D ℂ) (j : D)
    {p : ℝ} (hp : 0 ≤ p) (h : ∑ r, colMass (M r) j = p * ∑ r, mass (M r)) :
    ∃ P : Protocol D R, ∀ S : Finset B,
      |∑ r, selected (M r) S j - p * ∑ k, ∑ r, selected (M r) S k| ≤
        √p * localized P M := by
  obtain ⟨P,hP⟩ := measured_ratio shape M j h
  refine ⟨P, fun S => ?_⟩
  simp only [← P.preserves M S]
  rw [sum_comm (f := fun k r => selected (P.measure M r) S k),
    mul_sum, ← sum_sub_distrib, localized, mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ =>
    distinguish (P.measure M r) S j hp (hP r))

end Ordered

end Monitored.Local
