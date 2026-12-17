import Kpz.ThermalCurrent.VertexQuadraticIdentities

/-!
# The exceptional auxiliary gate at an arbitrary finite width

Summing the auxiliary levels gives the spin T. Its companion J is
the sum of the weighted transitions and their adjoints. These two
families obey all the algebraic identities of a quadratic gate.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.ThermalRegister.Casimir
open Reduction PairSpectrum

namespace ShortRoot

variable {Z Z' Z'' : Stage G} {B : Rep G (Fin N)} {t : Matrix (Fin N) Unit ℂ}

open Quadratic

namespace Ladder

variable (T : Ladder V h)

lemma strict : StrictMono (fun j => (N:ℝ) * (T.A j).cT) := by
  intro i j hij
  change (N:ℝ) * (T.level i).A.cT < (N:ℝ) * (T.level j).A.cT
  rw [T.size,T.size,levelCas,levelCas]
  have ht : (i:ℝ) < j := by exact_mod_cast hij
  have hp := T.pos
  nlinarith [Nat.cast_nonneg (α:=ℝ) i,mul_pos (sub_pos.mpr ht)
    (show 0 < (i:ℝ)+j+h-1 by linarith [Nat.cast_nonneg (α:=ℝ) i])]

lemma arrow_vector (s : ℕ) : Slices.Vector (ι:=T.base) T.A (T.arrow s) := by
  intro j a b
  rw [arrow,Matrix.mul_smul,Matrix.smul_mul,← smul_sub,A,A,E,(T.step j).vector]
  simp only [arrow,E,Finset.smul_sum,smul_smul]
  exact sum_congr rfl fun z _ => by congr 1; ring

lemma arrow_commutes (s j : ℕ) (a b : Fin N) :
    T.arrow s (j+1) a * T.arrow s j b = T.arrow s (j+1) b * T.arrow s j a := by
  simp only [arrow,E,Matrix.smul_mul,Matrix.mul_smul,T.commute j a b]

lemma arrow_ne (s j : ℕ) (hj : j < s) : ∃ a, T.arrow s j a ≠ 0 := by
  by_contra! h
  have he (a : Fin N) : (T.step j).E a = 0 :=
    (smul_eq_zero.mp (h a)).resolve_left (Complex.ofReal_ne_zero.mpr (T.η_pos hj).ne')
  have hh := (T.step j).norm
  simp only [he,Matrix.zero_mul,sum_const_zero] at hh
  exact one_ne_zero hh.symm

lemma W_herm (j : ℕ) : (T.W j)ᴴ = T.W j := by
  simp [W,Modes.spin,shift,Quadratic.coupling,conjTranspose_sum,conjTranspose_kronecker,
    (T.level j).A.herm,V.herm]

lemma F_eq (s j : ℕ) : (∑ a, T.arrow s j a ⊗ₖ V.T a) = T.F s j := by
  simp only [arrow,F,E,Transition.contracted,smul_kronecker,Finset.smul_sum]

abbrev Carrier (s : ℕ) := Slices.Space s T.base

abbrev slices (s : ℕ) : Slices (T.Carrier s) T.base s := Slices.standard s T.base

def create {β : Type} [Fintype β] [DecidableEq β]
    (Q : Slices β T.base s) : Quadratic V β s h where
  T := Q.total T.A
  J := Q.link (T.arrow s)
  pos := by linarith [T.pos]
  hermT := Q.total_herm T.A
  hermJ := Q.link_herm (T.arrow s)
  bracket := Q.bracket T.A
  vector := Q.vector T.A (T.arrow s) (T.arrow_vector s)
  connected := Q.connected T.A _ T.strict.injective (T.arrow_ne s)
  preserve := Q.preserve T.A
  diagonal := Q.diagonal T.A _ (T.arrow_commutes s)
  anti := by
    dsimp only
    rw [Q.tensor_spin,Q.tensor_link]
    simp_rw [T.F_eq]
    exact (Q.tensor d).anti T.W (T.F s) T.W_herm (T.anti s)
  square := by
    dsimp only
    rw [Q.tensor_spin,Q.tensor_link]
    simp_rw [T.F_eq]
    exact (Q.tensor d).square T.W (T.F s) (T.F_two s) (T.F_last s)
      (T.first_sum s) (fun _ => T.next_sum)
  no_pair := Q.no_pair T.A T.strict.injective
    (fun j => (T.modes j).trivial T.pos)

def register (s : ℕ) : Quadratic V (T.Carrier s) s h := T.create (T.slices s)

end Ladder
end ShortRoot
end Kpz.ThermalCurrent
