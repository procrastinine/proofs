import Kpz.Profile.ScatterFlagUnique
import Kpz.Profile.ScatterLiftCommutant

/-!
# A coherent resolution for every rectangular module

The highest equations give a closed graph for the family of pure
states. Compactness makes it continuous without a local choice of
basis for the plane. Equivariance and irreducibility then give the
normalized resolution of the identity.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter.RectangleModule

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d a s : ℕ} [NeZero d]
  (R : RectangleModule ι d a s)

def state (P : Plane (Fin d)) : Plane ι :=
  (R.marks_unique (retract_mem (firstBlock d a) P)).exists.choose

lemma state_spec (P : Plane (Fin d)) : R.Marks (retract (firstBlock d a) P) (R.state P) :=
  (R.marks_unique (retract_mem (firstBlock d a) P)).exists.choose_spec

lemma state_marks {P : Plane (Fin d)} (hp : P ∈ orbit (firstBlock d a)) :
    R.Marks P (R.state P) := by
  have h := R.state_spec P
  rwa [retract_of_mem _ hp] at h

lemma state_continuous : Continuous R.state := by
  let D := Plane (Fin d) × Plane ι
  let A (p : D) := retract (firstBlock d a) p.1
  let B (p : D) := p.2.val
  let T := {p : D | trace (B p) = 1}
  let W (M : Matrix (Fin d) (Fin d) ℂ) := {p : D |
    R.action (preserving (A p) M) * B p = ((s : ℂ) * trace ((A p).val * M)) • B p}
  have graph : Function.graph R.state = T ∩ ⋂ M, W M := by
    ext ⟨P, F⟩
    rw [Function.mem_graph, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro rfl
      exact ⟨(R.state_spec P).normalized, (R.state_spec P).weight⟩
    rintro ⟨ht, hw⟩
    exact (R.marks_unique (retract_mem _ P)).unique (R.state_spec P) ⟨ht, hw⟩
  have ha : Continuous fun p : D => (A p).val :=
    ((retract_continuous _).comp continuous_fst).subtype_val
  have hb : Continuous B := continuous_snd.subtype_val
  have hr : Continuous R.action := R.action.toContinuousLinearMap.continuous
  apply continuous_of_isClosed_graph
  rw [graph]
  refine (isClosed_eq hb.matrix_trace continuous_const).inter (isClosed_iInter fun M => ?_)
  have hm : Continuous fun p : D => preserving (A p) M :=
    continuous_const.sub (((continuous_const.sub ha).matrix_mul continuous_const).matrix_mul ha)
  exact isClosed_eq ((hr.comp hm).matrix_mul hb)
    ((continuous_const.mul (ha.matrix_mul continuous_const).matrix_trace).smul hb)

lemma state_covariant (u : unitaryGroup (Fin d) ℂ)
    {P : Plane (Fin d)} (hp : P ∈ orbit (firstBlock d a)) :
    R.state (rotatePlane u P) = rotatePlane (R.chosenLift u) (R.state P) := by
  have h : rotatePlane u P ∈ orbit (firstBlock d a) := by
    obtain ⟨v, rfl⟩ := hp
    exact ⟨u * v, rotatePlane_mul u v _⟩
  exact (R.marks_unique h).unique (R.state_marks h) ((R.is_lift u).transport (R.state_marks hp))

lemma state_intertwines (u : unitaryGroup (Fin d) ℂ)
    {P : Plane (Fin d)} (hp : P ∈ orbit (firstBlock d a)) :
    (R.state (rotatePlane u P)).val * (R.chosenLift u).val =
      (R.chosenLift u).val * (R.state P).val := by
  rw [R.state_covariant u hp]
  have h : (R.chosenLift u).valᴴ * (R.chosenLift u).val = 1 :=
    UnitaryGroup.star_mul_self (R.chosenLift u)
  simp only [rotatePlane, rotate, Matrix.mul_assoc, h, Matrix.mul_one]

def frame : Coherent ι (Plane (Fin d)) (orbitLaw (firstBlock d a)) :=
  orbitFrame (firstBlock d a) (fun P => (R.state P).val) R.state_continuous.subtype_val
    (fun u => (R.chosenLift u).val) (fun u _ hp => R.state_intertwines u hp)
    R.lift_commutant (fun _ hp => (R.state_marks hp).normalized)
    (fun P _ => (R.state P).property.isSelfAdjoint)
    (fun P _ => (R.state P).property.isIdempotentElem.eq)

lemma frame_moment {P : Plane (Fin d)} (hp : P ∈ orbit (firstBlock d a)) (i j : Fin d) :
    trace (R.frame.proj P * R.X i j) = (s : ℂ) * P.val i j := by
  have e : R.frame.proj P = (R.state P).val := by
    change (R.state (retract (firstBlock d a) P)).val = _
    rw [retract_of_mem _ hp]
  have h := R.marks_moment hp (R.state_marks hp) (Matrix.single j i 1)
  rw [R.action_single, one_smul, test_single, one_mul] at h
  rwa [e]

end Kpz.Profile.Scatter.RectangleModule
