import Kpz.ThermalRegister.PowerBasis
import Kpz.ThermalRegister.PowerBlock

/-!
# Extracting an irreducible representation from a highest vector

The input action can have many summands and the highest weight may
occur several times. Decompose the action orthogonally and retain
any summand with nonzero projection of the given highest vector.
The restriction inherits all Cartan and raising equations.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.ThermalCurrent Kpz.CurrentBound
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister.Casimir

variable {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin n)} {S : Setting N d}
variable {L J : Type} [Fintype L] [Fintype J] {R : RootBasis V L J}
  {ρ ω η : L → ℝ} {x : Fin N → ℝ} {s : ℝ} {X : Matrix (Fin n) Unit ℂ}
open Kpz.ThermalCurrent.Reduction

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {T : Fin N → Matrix ι ι ℂ} {P : Matrix ι ι ℂ}

variable {κ : Type} {Z : Matrix ι κ ℂ} {m : ℕ} {E : Matrix ι (Fin m) ℂ}
  {W : Rep G (Fin m)}

lemma restrict_lc (h : ∀ a, W.T a * Eᴴ = Eᴴ * T a)
    (u : Fin N → ℂ) :
    W.lc u * Eᴴ = Eᴴ * ∑ b, u b • T b := by
  simp only [W.lc_apply,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,h,Matrix.mul_smul]

lemma restrict_column (hV : V.cT ≠ 0)
    (h : ∀ a, W.T a * Eᴴ = Eᴴ * T a) (hn : Eᴴ * Z ≠ 0)
    (ht : ∀ a, (∑ b, hVec R a b • T b) * Z = (ω a:ℂ) • Z)
    (hr : ∀ j, (∑ b, eVec R j b • T b) * Z = 0) :
    ∃ Y, (onRep R hV W).HighestColumn ω Y := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
  let z := Matrix.of fun i (_ : Unit) => (Eᴴ * Z) i j
  have hz : z ≠ 0 := fun h => hj (congrArg (fun M => M i ()) h)
  have hc (M : One m) (i : Fin m) (k : Unit) :
      (M * z) i k = (M * (Eᴴ*Z)) i j := rfl
  refine ⟨z,hz,fun a => ?_,fun a => ?_⟩
  · change W.lc (eVec R a) * z = 0
    ext i k
    rw [hc,← Matrix.mul_assoc,restrict_lc h,Matrix.mul_assoc,hr,Matrix.mul_zero,
      Matrix.zero_apply,Matrix.zero_apply]
  change W.lc (hVec R a) * z = (ω a:ℂ) • z
  ext i k
  rw [hc,← Matrix.mul_assoc,restrict_lc h,Matrix.mul_assoc,ht,Matrix.mul_smul]
  rfl

/-- The existence of an irreducible representation with the specified
highest weight, in the same Lie coordinates as the reference action. -/
def Realizes (R : RootBasis V L J) (ω : L → ℝ) : Prop :=
  ∃ (m : ℕ) (_ : NeZero m) (W : Rep G (Fin m)) (U : RootBasis W L J),
    Matching U V R.H R.E ∧ ∃ X, U.HighestColumn ω X

theorem power_of_action (hV : V.cT ≠ 0) (hh : ∀ a, (T a)ᴴ = T a)
    (hc : HasBrackets G T) (hn : Z ≠ 0)
    (ht : ∀ a, (∑ b, hVec R a b • T b) * Z = (ω a:ℂ) • Z)
    (hr : ∀ j, (∑ b, eVec R j b • T b) * Z = 0) :
    Realizes R ω := by
  obtain ⟨F,inst,Q,hq,_,hf⟩ := decompose T hh
  obtain ⟨j,hj⟩ : ∃ j, Q j * Z ≠ 0 := by
    by_contra! hz
    have he := congrArg (fun M => M * Z) hf
    simp only [Matrix.sum_mul,hz,sum_const_zero,Matrix.one_mul] at he
    exact hn he.symm
  obtain ⟨m,hm,E,he,hp⟩ :=
    projection_isometry (hq j).herm (hq j).idem (hq j).nonzero
  obtain ⟨W,hW⟩ := block_rep (hq j) he hp hh hc
  have hz : Eᴴ * Z ≠ 0 := by
    intro h
    exact hj (by rw [← hp,Matrix.mul_assoc,h,Matrix.mul_zero])
  exact ⟨m,hm,W,onRep R hV W,onRep_matches R hV W,restrict_column hV hW hz ht hr⟩

end Kpz.ThermalRegister.Casimir
