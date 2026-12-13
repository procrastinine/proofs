module

public import Quench.FK.Determinant

/-!
# Spatial exchange and the opposite transverse direction

Measuring exchange favours an equality. Measuring the negative of
a colour change favours retaining an equality. At either kind of
measurement, the determinant of the two coefficient vectors, for
the identity and for the measurement, is positive.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

open Matrix Potts
variable {J C V E : Type*}

inductive Probe (J : Type*)
  | exchange (b : J × J)
  | field (j : J)

namespace Probe

variable [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

def matrix (X : Probe J) (C : Type*) [Fintype C] [DecidableEq C] :
    Matrix (J → C) (J → C) ℝ :=
  match X with
  | .exchange b => spatial C b
  | .field j => -transverse C j

def base (X : Probe J) (p : J → V × V) : Setoid V :=
  match X with
  | .exchange _ => links p univ
  | .field j => rest p (fun _ : Unit => j)

def pair (X : Probe J) (p : J → V × V) : V × V :=
  match X with
  | .exchange b => ((p b.1).1,(p b.2).1)
  | .field j => p j

def unitCoeff (X : Probe J) : Coeff :=
  match X with
  | .exchange _ => ⟨1,0⟩
  | .field _ => ⟨0,1⟩

def valueCoeff (X : Probe J) (C : Type*) [Fintype C] : Coeff :=
  match X with
  | .exchange _ => ⟨-1,q C⟩
  | .field _ => ⟨-1,1⟩

omit [Fintype J] [DecidableEq J] [DecidableEq C] in
theorem positive [Nonempty C] (X : Probe J) : 0 < X.unitCoeff.det (X.valueCoeff C) := by
  cases X <;> simp [unitCoeff, valueCoeff, Coeff.det, q, Fintype.card_pos]

/-- A description of the spin matrix at the cut by an affine test
of a single equality on top of the base identifications. -/
def describes (X : Probe J) (p : J → V × V) (A : Matrix (J → C) (J → C) ℝ)
    (v : Coeff) : Prop :=
  ∀ c : V → C, cutValue p A c = if X.base p ≤ Setoid.ker c then v.test (X.pair p) c else 0

omit [Fintype C] in
theorem identity (X : Probe J) (p : J → V × V) :
    X.describes p (1 : Matrix (J → C) (J → C) ℝ) X.unitCoeff := by
  intro c
  cases X with
  | exchange b => simp [cut_identity, base, unitCoeff, Coeff.test]
  | field j =>
    rw [← extend_id (fun _ : Unit => j), cut_extend]
    by_cases he : c (p j).1 = c (p j).2 <;>
      simp [base, unitCoeff, Coeff.test, pair, cutValue, Matrix.one_apply, δ, funext_iff, he]

theorem value (X : Probe J) (p : J → V × V) :
    X.describes p (X.matrix C) (X.valueCoeff C) := by
  intro c
  cases X with
  | exchange b =>
    simp [matrix, spatial, cutValue, Matrix.diagonal_apply, base, Coeff.test, valueCoeff, pair,
      links_le, Setoid.ker_def, funext_iff, sub_eq_add_neg, add_comm]
  | field j =>
    rw [matrix, transverse_local, show cutValue p (-extend (fun _ : Unit => j) (change C)) c =
      -cutValue p (extend (fun _ : Unit => j) (change C)) c from rfl, cut_extend]
    simp [change, base, pair, cutValue, Coeff.test, valueCoeff, sub_eq_add_neg]
    split <;> ring

end Probe

namespace Model

variable [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
  [Fintype C] [DecidableEq C] (P : Model V E) (r : Setoid V) (T : Finset E)
  {X Y : Probe J} {p z : J → V × V} {A B : Matrix (J → C) (J → C) ℝ} {u v : Coeff}

theorem cut_pair (hq : P.q = Potts.q C) (hA : X.describes p A u) (hB : Y.describes z B v) :
    P.spinTotal r T (fun c => cutValue p A c * cutValue z B c) =
      let s := r ⊔ (X.base p ⊔ Y.base z)
      let a := X.pair p
      let b := Y.pair z
      u.pair v (P.Z s T) (P.Z (s ⊔ wire a) T) (P.Z (s ⊔ wire b) T)
        (P.Z (s ⊔ wire a ⊔ wire b) T) := by
  dsimp only
  rw [← P.pair_insert _ _ hq, ← impose]
  apply congrArg (P.spinTotal r T)
  funext c
  by_cases hx : X.base p ≤ Setoid.ker c <;> by_cases hy : Y.base z ≤ Setoid.ker c <;>
    simp [hA c, hB c, sup_le_iff, hx, hy]

end Model

end Quench.FK
