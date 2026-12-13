import Kpz.Profile.ScatterEvaluation
import Kpz.Profile.ScatterInvariant

/-!
# Exchanging rows at coincident rapidities

The normalized exchange equations cut out a closed subset of the
product of the rapidity line with a compact unitary group. Projection
onto rapidity is closed, so existence at distinct rapidities implies
existence at every real rapidity. This argument does not require a
choice of limiting phase.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound Set
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter.Evaluation

variable {ι κ d : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype d] [LinearOrder d] [Nonempty d]
  {s t : ℝ} (A : Evaluation ι d s) (B : Evaluation κ d t)

def Exchanges (u v : ℝ) (U : unitaryGroup (ι × κ) ℂ) : Prop :=
  U.val *ᵥ pairVector A.ξ B.ξ = pairVector A.ξ B.ξ ∧
    ∀ z : ℂ,
      Intertwines U.val
        (spectralFactor ((auxHom ι κ).mapMatrix A.Z) u z *
          spectralFactor ((siteHom ι κ).mapMatrix B.Z) v z)
        (spectralFactor ((siteHom ι κ).mapMatrix B.Z) v z *
          spectralFactor ((auxHom ι κ).mapMatrix A.Z) u z)

lemma exchanges_closed (u : ℝ) :
    IsClosed {x : ℝ × unitaryGroup (ι × κ) ℂ | A.Exchanges B u x.1 x.2} := by
  have hu : Continuous (fun x : ℝ × unitaryGroup (ι × κ) ℂ => x.2.val) :=
    continuous_snd.subtype_val
  simp only [Exchanges, Intertwines, Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_eq (hu.matrix_mulVec continuous_const) continuous_const).inter
    (isClosed_iInter fun z => isClosed_iInter fun i => isClosed_iInter fun j => ?_)
  have hY : Continuous fun x : ℝ × unitaryGroup (ι × κ) ℂ =>
      spectralFactor ((siteHom ι κ).mapMatrix B.Z) x.1 z := by
    unfold spectralFactor
    fun_prop
  exact isClosed_eq (hu.matrix_mul (((continuous_const.matrix_mul hY).matrix_elem i j)))
    (((hY.matrix_mul continuous_const).matrix_elem i j).matrix_mul hu)

theorem exists_exchange (u v : ℝ) : ∃ U, A.Exchanges B u v U := by
  let : CompactSpace (unitaryGroup (ι × κ) ℂ) := compact_unitary
  let E := {x : ℝ × unitaryGroup (ι × κ) ℂ | A.Exchanges B u x.1 x.2}
  have hc : IsClosed (Prod.fst '' E) :=
    isClosedMap_fst_of_compactSpace _ (A.exchanges_closed B u)
  have hs : {u}ᶜ ⊆ Prod.fst '' E := by
    intro w hw
    obtain ⟨W, h⟩ := A.exchange B (Ne.symm (show w ≠ u from hw))
    exact ⟨(w, W), h, rfl⟩
  obtain ⟨⟨w, W⟩, h, he⟩ := closure_minimal hs hc ((dense_compl_singleton u) v)
  change w = v at he
  subst w
  exact ⟨W, h⟩

def interchange (u v : ℝ) : unitaryGroup (ι × κ) ℂ := (A.exists_exchange B u v).choose

lemma interchange_spec (u v : ℝ) :
    A.Exchanges B u v (A.interchange B u v) := (A.exists_exchange B u v).choose_spec

end Kpz.Profile.Scatter.Evaluation
