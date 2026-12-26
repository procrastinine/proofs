import Kpz.Fluctuation.Abelian
import Kpz.Fluctuation.Substitution

/-!
# Invariance of field observables

A unitary which transports test multipliers in both directions
normalizes the whole algebra. In particular the physical flow
preserves this algebra and fixes the constant function.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

open Kpz.Transport Kpz.Fibre Kpz.Profile.Cut Kpz.ZeroMomentum

variable {q : Mat (Fin d)} {b : ℕ → ℤ} {t : ℝ} {X Y : ℕ → Hs d}

open UniformSpace

open Kpz.ModeExclusion.Quantum

variable {Z : ℕ → Hs d} {F : Window d L}

variable {A B : Operator d}

variable {V : Space d ≃ₗᵢ[ℂ] Space d} {T S : ℕ → Hs d →L[ℂ] Hs d}

structure Substitutes (V : Space d ≃ₗᵢ[ℂ] Space d) : Prop where
  fixed : V (unitVec d) = unitVec d
  forward : ∀ {A}, A ∈ observables d → V.conjStarAlgEquiv A ∈ observables d
  backward : ∀ {A}, A ∈ observables d → V.symm.conjStarAlgEquiv A ∈ observables d

lemma transports (hs : ∀ N, Realized (S N)) (hu : Induces S V.symm)
    (ha : A ∈ observables d) : V.conjStarAlgEquiv A ∈ observables d := by
  apply mem_observables.mpr
  intro x
  apply V.conjStarAlgEquiv.symm.injective
  let e := V.conjStarAlgEquiv
  change e.symm (multiplier x * e A) = e.symm (e A * multiplier x)
  rw [map_mul,map_mul,e.symm_apply_apply]
  unfold e
  rw [
    LinearIsometryEquiv.symm_conjStarAlgEquiv]
  exact observable_commute (Induces.conj_test hs hu x) ha

theorem substitutes (ht : ∀ N, Realized (T N)) (hv : Induces T V)
    (hs : ∀ N, Realized (S N)) (hu : Induces S V.symm) : Substitutes V :=
  ⟨Induces.fixed ht hv,fun ha => transports hs hu ha,fun ha => transports
    (V:=V.symm) ht hv ha⟩

lemma flow_symm (hd : 2 ≤ d) (t : ℝ) : (flow hd t).symm = flow hd (-t) := by
  ext x
  apply (flow hd t).injective
  rw [LinearIsometryEquiv.apply_symm_apply,flow_apply,flow_apply,← evolution_add,
    add_neg_cancel,evolution_zero]

theorem flow_substitutes (hd : 2 ≤ d) (t : ℝ) : Substitutes (flow hd t) := by
  refine substitutes (fun _ => time_realized _) (time_induces hd t)
    (S:=physical d (-t)) (fun _ => time_realized _) ?_
  rw [flow_symm]
  exact time_induces hd (-t)

namespace Substitutes

lemma reverse (h : Substitutes V) : Substitutes V.symm :=
  ⟨V.symm_apply_eq.mpr h.fixed.symm,h.backward,h.forward⟩

def action (h : Substitutes V) : observables d →⋆ₐ[ℂ] observables d :=
  (V.conjStarAlgEquiv.toStarAlgHom.comp (observables d).subtype).codRestrict (observables d)
    (fun A => h.forward A.property)

lemma action_apply (h : Substitutes V) (A : observables d) (v : Space d) :
    (h.action A).val v = V (A.val (V.symm v)) := rfl

lemma action_reverse (h : Substitutes V) (A : observables d) :
    h.action (h.reverse.action A) = A := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro v
  rw [action_apply,action_apply,LinearIsometryEquiv.symm_symm,
    V.apply_symm_apply,V.apply_symm_apply]

end Substitutes

end Kpz.Fluctuation
