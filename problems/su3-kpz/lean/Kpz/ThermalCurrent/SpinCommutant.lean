import Kpz.Yangian.SpinDichotomy
import Kpz.Yangian.Triangle
import Kpz.ThermalCurrent.VertexReachAbsorption
import Kpz.Yangian.MixedLegs

/-!
# The register commutant of a non-scalar symmetric gate

The register operators commuting with a gate form a unital star
algebra. Conservation of the sum of the two spins makes this
algebra invariant under commutators with the register spin.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.Rows Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.ThermalCurrent.Reach

variable {N d : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {A : Rep G α} {V : Rep G (Fin d)} {R : Gate α d}

open Kpz.Yangian.Mixed

def silent (R : Gate α d) : Submodule ℂ (Mat α) where
  carrier := {X | Commute (auxHom α (Fin d) X) R.R}
  zero_mem' := by simp
  add_mem' := by
    intro X Y hx hy
    simp only [Set.mem_ofPred_eq,map_add] at *
    exact hx.add_left hy
  smul_mem' := by
    intro c X hx
    simp only [Set.mem_ofPred_eq,map_smul] at *
    exact hx.smul_left c

lemma silent_star : SelfAdjointSpace (silent R) := by
  intro X hx
  change Commute (auxHom α _ X) R.R at hx
  have he := (comm_conjTranspose_of_unitary R.unit_right hx.symm).eq
  have ht := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_auxHom,conjTranspose_conjTranspose] at ht
  exact ht

lemma silent_mul {X Y : Mat α} (hx : X ∈ silent R) (hy : Y ∈ silent R) :
    X*Y ∈ silent R := by
  change Commute (auxHom α _ X) R.R at hx
  change Commute (auxHom α _ Y) R.R at hy
  change Commute (auxHom α _ (X*Y)) R.R
  rw [map_mul]
  exact hx.mul_left hy

lemma silent_stable {S : Mat α} {q : One d} (hr : Commute R.R (pair S q)) :
    ∀ X ∈ silent R, adM S X ∈ silent R := by
  intro X hx
  change Commute (auxHom α _ X) R.R at hx
  change Commute (auxHom α _ (adM S X)) R.R
  have he := commute_ad hr.eq hx.symm.eq
  have eq : auxHom α _ (adM S X) =
      adM (pair S q) (auxHom α _ X) := by
    simp only [ad_apply,Mixed.pair,map_sub,map_mul,add_mul,mul_add,
      aux_site_comm,add_sub_add_right_eq_sub]
  rw [eq]
  exact (show Commute R.R _ from he).symm

lemma silent_invariant (hr : ∀ i, Commute R.R (pair (A.T i) (V.T i))) :
    SpinAlgebra A (silent R) := by
  refine ⟨?_,silent_mul,silent_star,fun i => silent_stable (hr i)⟩
  change Commute (auxHom α (Fin d) 1) R.R
  rw [map_one]
  exact Commute.one_left _

theorem scalar_commutant [Nonempty α]
    (hr : ∀ i, Commute R.R (pair (A.T i) (V.T i))) (hn : ∀ z : ℂ, R.R ≠ z • 1)
    (X : Mat α) (hx : Commute (auxHom α _ X) R.R) : ∃ z : ℂ, X = z • 1 := by
  rcases (silent_invariant hr).dichotomy with h | h
  · have hA (i) : Commute R.R (auxHom α (Fin d) (A.T i)) :=
      (show Commute _ R.R from h i).symm
    have hB (i) : Commute R.R (siteHom α (Fin d) (V.T i)) := by
      have he := (hr i).sub_right (hA i)
      rwa [Mixed.pair,add_sub_cancel_left] at he
    obtain ⟨z,hz⟩ := pair_commutant A V R.R (fun i => (hA i).eq) (fun i => (hB i).eq)
    exact (hn z hz).elim
  exact h X hx

end Kpz.ThermalCurrent.Reach
