import Kpz.Inputs.EndSymDimension
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Differential
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Dimension

noncomputable section
open TauCeti Module
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Kpz.Inputs

/-- The dimension of the irreducible Lie module of the given rational highest weight. -/
theorem finrank_glIrreducible_weight {d : ℕ} (l : DominantWeight d) :
    finrank ℂ (glIrreducible d (fun i => (l.val i : ℂ))) = weylDimension l := by
  letI : AddCommGroup (weylModuleOfShape ℂ d l.detShiftShape).toSubmodule := inferInstance
  letI := LieRingModule.compLieHom (weylModuleOfShape ℂ d l.detShiftShape).toSubmodule
    (isRationalRep_rationalWeylRep d l).differential
  obtain ⟨e⟩ := nonempty_lieModuleEquiv_rationalWeylRep_glIrreducible l
  exact e.toLinearEquiv.finrank_eq.symm.trans (finrank_rationalWeylFDRep ℂ d l)

theorem endWeight_rank (n j : ℕ) :
    finrank ℂ (glIrreducible (n+2) (fun i => ((endWeight n j).val i : ℂ))) +
      ((j+n).choose (n+1))^2 = ((j+n+1).choose (n+1))^2 := by
  rw [finrank_glIrreducible_weight, endWeight_dimension]

theorem endWeight_rank_sum (n t : ℕ) :
    (∑ j : Fin (t+1), finrank ℂ (glIrreducible (n+2) (fun i => ((endWeight n j.val).val i : ℂ)))) =
      ((t+n+1).choose (n+1))^2 := by
  induction t with
  | zero => simpa using endWeight_rank n 0
  | succ t ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    have e := endWeight_rank n (t+1)
    rw [show t+1+n = t+n+1 by omega] at e
    rw [show t+1+n = t+n+1 by omega]
    omega

end Kpz.Inputs
