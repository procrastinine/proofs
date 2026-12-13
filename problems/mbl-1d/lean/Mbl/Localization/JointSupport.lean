module

public import Mbl.Localization.Sectors

/-!
# Physical support with a mobile spin and a conserved label at each site

A controlled spin operator supported on a set of mobile spins need
not be local if it reads distant labels. If its dependence on the labels
is confined to the same region, its support is local even for arbitrary
permutations mixing the two degrees of freedom at each exterior site.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Mbl.Memory Mbl.Memory.Ising Mbl.Memory.ProductSystem

variable {I : Type*} {S : Finset I}

/-- Matrix entries of a supported operator are unchanged by replacing
the common exterior of their two configurations. -/
theorem fixed_exterior {σ : I → Type*} {X : Op σ} (h : OnSites S X)
    {a b c d : Config σ} (hab : Outside S a b) (hcd : Outside S c d)
    (hac : ∀ k ∈ S, a k = c k) (hbd : ∀ k ∈ S, b k = d k) : X a b = X c d := by
  classical
  let g : Relabel σ := fun k => if k ∈ S then Equiv.refl _ else Equiv.swap (a k) (c k)
  have hg : ∀ k ∈ S, ∀ v, g k v = v := fun k hk v => by simp [g, hk]
  have ha : relabel g a = c := by
    funext k
    by_cases hk : k ∈ S
    · exact (hg k hk _).trans (hac k hk)
    · simp [relabel, g, hk]
  have hb : relabel g b = d := by
    funext k
    by_cases hk : k ∈ S
    · exact (hg k hk _).trans (hbd k hk)
    · simp [relabel, g, hk, ← hab k hk, ← hcd k hk]
  have he := h.fixed g hg a b
  rw [ha, hb] at he
  exact he.symm

namespace Sector

variable {α : Type*}

/-- Regroup the two degrees of freedom by splitting mobile spins from
their labels. No Hilbert space dimensions are added or removed. -/
def regroup (I α : Type*) : (I → Bool × α) ≃ Bits I × (I → α) where
  toFun x := (fun i => (x i).1, fun i => (x i).2)
  invFun y := fun i => (y.1 i, y.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Physical support on the specified sites, each carrying both a
mobile spin and a conserved label. -/
def JointOn (S : Finset I) (Y : Operator I (I → α)) : Prop :=
  OnSites S (Y.submatrix (regroup I α) (regroup I α) : Op (fun _ : I => Bool × α))

variable [Fintype I] [DecidableEq α] {X : (I → α) → Spin.Operator I}

theorem block_support (h : ∀ τ, OnSites S (X τ : Op (fun _ : I => Bool)))
    (a b : I → Bool × α)
    (he : blockDiagonal X (regroup I α a) (regroup I α b) ≠ 0) :
    Outside S (σ := fun _ => Bool × α) a b := by
  let x := regroup I α a
  let y := regroup I α b
  change blockDiagonal X x y ≠ 0 at he
  rw [Matrix.blockDiagonal_apply] at he
  split at he
  · next hf =>
    have ho := (h x.2).support x.1 y.1 he
    intro k hk
    exact Prod.ext (ho k hk) (congrFun hf k)
  · exact (he rfl).elim

/-- Control by labels from the same region preserves genuine tensor
product support. The hypotheses permit an arbitrary matrix in each sector. -/
theorem joint_support (h : ∀ τ, OnSites S (X τ : Op (fun _ : I => Bool)))
    (hs : ∀ τ υ, (∀ k ∈ S, τ k = υ k) → X τ = X υ) :
    JointOn S (blockDiagonal X) := by
  refine ⟨block_support h, ?_⟩
  intro g hg a b
  let c := relabel g a
  let d := relabel g b
  have hc (k : I) (hk : k ∈ S) : c k = a k := hg k hk _
  have hd (k : I) (hk : k ∈ S) : d k = b k := hg k hk _
  have ho : Outside S c d ↔ Outside S a b := by
    constructor
    · exact fun h k hk => (g k).injective (h k hk)
    · exact fun h k hk => congrArg (g k) (h k hk)
  change blockDiagonal X (regroup I α c) (regroup I α d) =
    blockDiagonal X (regroup I α a) (regroup I α b)
  by_cases hab : Outside S a b
  · have hcd := ho.mpr hab
    have he : (regroup I α c).2 = (regroup I α d).2 ↔ (regroup I α a).2 = (regroup I α b).2 := by
      constructor
      · intro he
        funext k
        change (a k).2 = (b k).2
        by_cases hk : k ∈ S
        · rw [← hc k hk, ← hd k hk]
          exact congrFun he k
        · rw [hab k hk]
      · intro he
        funext k
        change (c k).2 = (d k).2
        by_cases hk : k ∈ S
        · rw [hc k hk, hd k hk]
          exact congrFun he k
        · rw [hcd k hk]
    have hu := hs (regroup I α c).2 (regroup I α a).2
      (fun k hk => congrArg Prod.snd (hc k hk))
    have hm : X (regroup I α a).2 (regroup I α c).1 (regroup I α d).1 =
        X (regroup I α a).2 (regroup I α a).1 (regroup I α b).1 :=
      fixed_exterior (h _) (fun k hk => congrArg Prod.fst (hcd k hk))
        (fun k hk => congrArg Prod.fst (hab k hk)) (fun k hk => congrArg Prod.fst (hc k hk))
        (fun k hk => congrArg Prod.fst (hd k hk))
    simp only [Matrix.blockDiagonal_apply, he, hu, hm]
  · have h₁ := not_ne_iff.mp (mt (block_support h c d) (mt ho.mp hab))
    have h₂ := not_ne_iff.mp (mt (block_support h a b) hab)
    exact h₁.trans h₂.symm

end Sector

end Mbl.Localization
