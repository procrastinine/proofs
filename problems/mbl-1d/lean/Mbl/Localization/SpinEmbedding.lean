module

public import Mbl.Localization.SpinSupport
public import Mbl.Memory.Inclusion

/-!
# Consistency of the Jordan–Wigner transformation on intervals

The extra parity string in an enlarged interval cancels between any
two ladder operators from the smaller interval. Thus the physical spin
embedding agrees with zero extension of the wave function for every
signed mode occupation.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Finset Mbl.Memory Mbl.Memory.Ising Mbl.Memory.ProductSystem
open scoped Matrix.Norms.L2Operator

namespace Spin

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {p : I → ℤ} {r : J → ℤ} {e : I ↪ J}

/-- The tensor product inclusion of the spins along a site embedding. -/
def embed (e : I ↪ J) : Operator I →⋆ₙₐ[ℂ] Operator J :=
  includeSites e (τ := fun _ => Bool) (σ := fun _ => Bool) (fun _ => Equiv.refl _)

open scoped Classical in
theorem embed_entry (e : I ↪ J) (X : Operator I) (x y : Bits J) :
    embed e X x y = if ∀ k ∉ Set.range e, x k = y k then X (x ∘ e) (y ∘ e) else 0 :=
  includeSites_apply e (τ := fun _ => Bool) (σ := fun _ => Bool)
    (fun _ => Equiv.refl _) X x y

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem agree_iff (e : I ↪ J) (x y : Bits J) :
    x = y ↔ (∀ k ∉ Set.range e, x k = y k) ∧ x ∘ e = y ∘ e := by
  constructor
  · rintro rfl
    exact ⟨fun _ _ => rfl, rfl⟩
  · rintro ⟨h, he⟩
    funext k
    by_cases hk : k ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hk
      exact congrFun he i
    · exact h k hk

theorem embed_one (e : I ↪ J) : embed e 1 = 1 := by
  ext x y
  rw [embed_entry, Matrix.one_apply, Matrix.one_apply]
  simp only [agree_iff e x y]
  split_ifs <;> tauto

omit [Fintype I] [Fintype J] in
theorem restrict_flip (e : I ↪ J) (i : I) (x : Bits J) :
    flip (e i) x ∘ e = flip i (x ∘ e) := by
  funext k
  by_cases hk : k = i
  · subst k
    simp
  · simp only [Function.comp_apply, flip_other hk, flip_other (e.injective.ne hk)]

omit [Fintype I] [Fintype J] in
theorem two_flips (e : I ↪ J) (i j : I) (x y : Bits J) :
    flip (e j) (flip (e i) x) = y ↔
      (∀ k ∉ Set.range e, x k = y k) ∧ flip j (flip i (x ∘ e)) = y ∘ e := by
  rw [agree_iff e, restrict_flip, restrict_flip]
  refine and_congr_left' ?_
  exact forall_congr' fun k => forall_congr' fun hk => by
    rw [flip_other (show k ≠ e j from fun he => hk ⟨j, he.symm⟩),
      flip_other (show k ≠ e i from fun he => hk ⟨i, he.symm⟩)]

/-- The old sites have their original positions, and no added site
lies strictly between two old ones. -/
structure IntervalMap (p : I → ℤ) (r : J → ℤ) (e : I ↪ J) : Prop where
  position : ∀ i, r (e i) = p i
  exterior : ∀ k ∉ Set.range e, ∀ i j, r k < r (e i) ↔ r k < r (e j)

theorem IntervalMap.parity (h : IntervalMap p r e) (i j : I) (x : Bits J) :
    Spin.parity p i (x ∘ e) * Spin.parity p j (flip i (x ∘ e)) =
      Spin.parity r (e i) x * Spin.parity r (e j) (flip (e i) x) := by
  simp only [parity_prod, ← Finset.prod_mul_distrib]
  refine Fintype.prod_of_injective e e.injective _ _ ?_ ?_
  · intro k hk
    simp only [h.exterior k hk i j, mark_other (show k ≠ e i from fun he => hk ⟨i, he.symm⟩)]
    split <;> simp [mark_sq]
  · intro k
    rw [h.position, h.position, h.position, ← restrict_flip]
    rfl

/-- Even ladder products have the same physical action after embedding. -/
theorem IntervalMap.pair (h : IntervalMap p r e) (i j : I) (b d : Bool) :
    embed e (ladder p i b * ladder p j d) = ladder r (e i) b * ladder r (e j) d := by
  ext x y
  have he : flip i (x ∘ e) j = flip (e i) x (e j) := congrFun (restrict_flip e i x).symm j
  rw [embed_entry, ladder_pair, ladder_pair, h.parity, he]
  simp only [Function.comp_apply, two_flips e i j x y]
  split_ifs <;> tauto

end Spin

end Mbl.Localization
