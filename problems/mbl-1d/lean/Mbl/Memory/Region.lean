module

public import Mbl.Memory.Bounds

/-!
# Local changes of product configurations

Site alphabets may differ. The same region and gap conditions apply to
classical Ising signs and to quantum systems with more states at a site.

-/

@[expose] public section

noncomputable section

namespace Mbl.Memory

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Ising

variable {I : Type*} {σ : I → Type*} {S T : Finset I}

/-- A configuration in a finite product basis. -/
abbrev Config (σ : I → Type*) := (i : I) → σ i

/-- The transition from `x` to `y` changes only sites in `S`. -/
def Outside (S : Finset I) (x y : Config σ) : Prop := ∀ i ∉ S, x i = y i

theorem Outside.mono {x y : Config σ} (h : Outside S x y) (hST : S ⊆ T) :
    Outside T x y := fun i hi => h i (mt (@hST i) hi)

theorem Outside.symm {x y : Config σ} (h : Outside S x y) :
    Outside S y x := fun i hi => (h i hi).symm

theorem Outside.trans {x y z : Config σ} (h : Outside S x y) (g : Outside S y z) :
    Outside S x z := fun i hi => (h i hi).trans (g i hi)

/-- Gap condition for transitions changing sites only in `S`. The exterior
configuration can be arbitrary. -/
def Gap (D : Config σ → ℝ) (S : Finset I) (δ : ℝ) : Prop :=
  ∀ x y, x ≠ y → Outside S x y → δ ≤ |D x - D y|

theorem Gap.restrict {D : Config σ → ℝ} {δ : ℝ} (h : Gap D T δ) (hST : S ⊆ T) :
    Gap D S δ := fun x y hxy hloc => h x y hxy (hloc.mono hST)

/-- For transitions in `S`, the difference of the two energies can be
computed by inspecting only `T`. -/
def Influence (W : Config σ → ℝ) (S T : Finset I) : Prop :=
  ∀ x y, Outside S x y → ∀ u v, Outside S u v →
    (∀ i ∈ T, x i = u i) → (∀ i ∈ T, y i = v i) → W x - W y = W u - W v

theorem Influence.restrict {U : Finset I} {W : Config σ → ℝ} (h : Influence W S T)
    (hUS : U ⊆ S) : Influence W U T :=
  fun x y hxy u v huv => h x y (hxy.mono hUS) u v (huv.mono hUS)

variable [DecidableEq I]

/-- Copy a word onto a specified region, leaving the exterior unchanged. -/
def patch (S : Finset I) (u : (i : S) → σ i) (x : Config σ) : Config σ :=
  fun i => if hi : i ∈ S then u ⟨i, hi⟩ else x i

theorem patch_outside (S : Finset I) (u : (i : S) → σ i) (x : Config σ) :
    Outside S x (patch S u x) := fun i hi => by simp [patch, hi]

theorem patch_eq {i : I} (hi : i ∈ S) (x y : Config σ) :
    patch S (fun k => y k) x i = y i := by simp [patch, hi]

end Ising
end Mbl.Memory
