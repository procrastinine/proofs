module

public import Quench.FK.Window

/-!
# Transport of a local event by a finite graph embedding

The test list can contain edges and pairs at the same time. All
connectivity tests see the pulled-back boundary partition.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK.Model

variable {V W E F I : Type*} [DecidableEq E] [DecidableEq F]
  {P : Model V E} {Q : Model W F} {v : W → V} {e : F ↪ E} {A : Finset F}

def testMap (v : W → V) (e : F → E) (τ : Test W F) : Test V E :=
  Sum.map e (Prod.map v v) τ

omit [DecidableEq E] [DecidableEq F] in
theorem testMap_comp {X J : Type*} (w : X → W) (a : J → F) (τ : Test X J) :
    testMap v e (testMap w a τ) = testMap (v ∘ w) (e ∘ a) τ := by
  cases τ <;> rfl

namespace Chart

variable (h : Chart P Q v e A)
include h

theorem outcome_map (r : Setoid V) {ω : Finset F} (hω : ω ⊆ A) (τ : Test W F) :
    P.outcome r (testMap v e τ) (ω.map e) = Q.outcome (r.comap v) τ ω := by
  rcases τ with a|b
  · simp [outcome,testMap,occupied]
  exact h.connectivity r hω b

variable [Finite V] [Finite W]

theorem inspect_map (r : Setoid V) (J : I → Test W F) (g : (I → ℝ) → ℝ) :
    P.inspect (fun i => testMap v e (J i)) g r (A.map e) =
      Q.inspect J g (r.comap v) A := by
  rw [inspect,h.mean r]
  exact Q.mean_congr _ _ fun ω hω => congrArg g (funext fun i => h.outcome_map r hω _)

theorem inspect_free (hv : Function.Injective v) (J : I → Test W F) (g : (I → ℝ) → ℝ) :
    P.inspect (fun i => testMap v e (J i)) g ⊥ (A.map e) = Q.inspect J g ⊥ A := by
  rw [h.inspect_map]
  have he : (⊥ : Setoid V).comap v = ⊥ := by
    ext a b
    exact hv.eq_iff
  rw [he]

end Chart

end Quench.FK.Model
