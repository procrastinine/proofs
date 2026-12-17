import Kpz.ThermalCorrected.IntervalResponse
import Kpz.YangianCorrected.QuotientLog
import Kpz.YangianCorrected.RotationAlgebra

/-!
# The commutator missing from the window logarithm

When the two physical fields commute, only the register commutator
survives in their spin bonds. It gives precisely the ordered cross
product of the two fields.
-/

noncomputable section
namespace Kpz.ThermalTransport.FiniteRow.SpinMoment

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Matrix Complex PowerSeries
open scoped Kronecker Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

variable {α : Type}
open Cartesian Conjugation

variable {β : Type} {T : Cartesian (Mat β)}
    {X Y : Cartesian (Mat α)}

lemma bond_add (T : Cartesian (Mat β)) (X Y : Cartesian (Mat α)) :
    spinBond T (X+Y) = spinBond T X + spinBond T Y := by
  simp only [spinBond,Pi.add_apply,kronecker_add,Finset.sum_add_distrib]

lemma bond_sub (T : Cartesian (Mat β)) (X Y : Cartesian (Mat α)) :
    spinBond T (X-Y) = spinBond T X - spinBond T Y := by
  rw [eq_sub_iff_add_eq,← bond_add,sub_add_cancel]

lemma tensor_zero (X : Mat α) :
    (0:Mat β) ⊗ₖ X = 0 := by
  ext i j
  simp

lemma bond_zero (T : Cartesian (Mat β)) :
    spinBond T (0 : Cartesian (Mat α)) = 0 := by
  simpa using (bond_sub T (0:Cartesian (Mat α)) 0)

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

lemma bond_pair {X Y : Mat α} (h : Commute Y X) (A B : Mat β) :
    ⁅A ⊗ₖ X,B ⊗ₖ Y⁆ = ⁅A,B⁆ ⊗ₖ (Y * X) := by
  rw [Ring.lie_def,Ring.lie_def,← mul_kronecker_mul,← mul_kronecker_mul,h.eq,sub_kron]

lemma bond_bracket (h : Cartesian.Vector T T) (hv : ∀ i j, Commute (Y i) (X j)) :
    ⁅spinBond T X,spinBond T Y⁆ = -(I • spinBond T (cross Y X)) := by
  simp only [spinBond,Fin.sum_univ_three,add_lie,lie_add,
    bond_pair (hv _ _),h.xy,h.xz,h.yz,h.yx,h.zz,h.yy,h.xx,h.zx,h.zy,
    tensor_zero,cross]
  ext i j
  simp [mul_sub]
  ring

def firstField (s : ℕ) (X : Cartesian (Mat α)) :=
  (2*I/s) • spinBond (spin s) X

def secondField (s : ℕ) (X : Cartesian (Mat α)) :=
  (4*I/(s:ℂ)^2) • spinBond (spin s) X

omit [Fintype α] [DecidableEq α] in
lemma first_add (s : ℕ) (X Y : Cartesian (Mat α)) :
    firstField s (X+Y) = firstField s X + firstField s Y := by
  rw [firstField,bond_add,smul_add]
  rfl

omit [Fintype α] [DecidableEq α] in
lemma second_add (s : ℕ) (X Y : Cartesian (Mat α)) :
    secondField s (X+Y) = secondField s X + secondField s Y := by
  rw [secondField,bond_add,smul_add]
  rfl

theorem field_bracket (s : ℕ) (hv : ∀ i j, Commute (Y i) (X j)) :
    firstField s X * firstField s Y - firstField s Y * firstField s X =
      secondField s (cross Y X) := by
  rw [firstField,firstField,secondField,← Ring.lie_def,smul_commutator,
    comm_smul,bond_bracket (Symmetric.vector s) hv,← neg_smul,smul_smul,smul_smul]
  congr 1
  rw [← pow_two,div_pow,mul_pow,I_sq]
  ring

structure Symbols (s : ℕ) (P : PowerSeries (PairM (SymIdx 2 s) α))
    (Q Z : Cartesian (Mat α)) : Prop where
  initial : coeff 0 P = 1
  first : coeff 1 P = firstField s Q
  second : secondLog P = secondField s Z

theorem Symbols.one (s : ℕ) : Symbols (α:=α) s 1 0 0 := by
  constructor <;> simp [firstField,secondField,bond_zero,secondLog]

variable {s : ℕ} {U V B P : PowerSeries (PairM (SymIdx 2 s) α)}
    {Q Z S D W H : Cartesian (Mat α)}

theorem Symbols.step (hu : Symbols s U Q Z)
    (hv : Symbols s V (Q+S) (Z+cross Q S+D))
    (hp : Symbols s P (W+Q) H) (he : B*U=1)
    (hw : ∀ i j, Commute (W i) (S j)) :
    Symbols s (V*(B*P)) ((W+Q)+S) (H+cross (W+Q) S+D) := by
  obtain ⟨h₀,h₁,h₂⟩ := quotient_log hv.initial hu.initial hp.initial he
  refine ⟨h₀,h₁.trans ?_,h₂.trans ?_⟩
  · rw [hv.first,hu.first,hp.first,first_add s Q S,first_add s (W+Q) S]
    abel
  · have ha : cross (W+Q) S = cross W S + cross Q S := Rotation.turn_add W Q S
    rw [hv.first,hu.first,hp.first,first_add s Q S,first_add s W Q,
      add_sub_cancel_left,add_sub_cancel_right,field_bracket s hw,hv.second,hu.second,
      hp.second,ha]
    simp only [second_add]
    abel

end Kpz.ThermalTransport.FiniteRow.SpinMoment

