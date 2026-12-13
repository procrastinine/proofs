module

public import Quench.Pairings.Vectors

/-!
# The two possible orientations at a reconnected bond
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Bethe.Pairings

open Four
open scoped Classical

variable {n m : ℕ}
variable {A : Matching n} {i k : Fin (2*n)} {y z : Arrows n}

/-- Swapping the bits on a single incoming bond. -/
def Exchanged (y z : Arrows n) (i : Fin (2*n)) :=
  ∀ p, bits z p = bits y (Equiv.swap (prev i) i p)

theorem Exchanged.symm (h : Exchanged y z i) : Exchanged z y i := by
  intro p
  simp [h _]

theorem Exchanged.left (h : Exchanged y z i) : bits z (prev i) = bits y i := by
  rw [h,Equiv.swap_apply_left]

theorem Exchanged.right (h : Exchanged y z i) : bits z i = bits y (prev i) := by
  rw [h,Equiv.swap_apply_right]

theorem Exchanged.other (h : Exchanged y z i) {j : Fin (2*n)} (hl : j ≠ prev i) (hr : j ≠ i) :
    bits z j = bits y j := by rw [h,Equiv.swap_apply_of_ne_of_ne hl hr]

theorem fits.swap (hy : fits A y) (hs : Exchanged y z i) (ha : A.pair i = prev i) :
    fits A z := by
  have he : A.pair (prev i) = i := ((A.pair_eq i _).mp ha).symm
  have hu : bits y (prev i) ≠ bits y i := ha ▸ hy i
  intro j
  by_cases hl : j=prev i
  · rw [hl,he,hs.right,hs.left]
    exact hu
  by_cases hr : j=i
  · rw [hr,ha,hs.left,hs.right]
    exact hu.symm
  have hj : A.pair j ≠ i := by rw [Ne,A.pair_eq,ha];exact hl
  have hj' : A.pair j ≠ prev i := by rw [Ne,A.pair_eq,he];exact hr
  rw [hs.other hl hr,hs.other hj' hj]
  exact hy j

private theorem bit_unique : ∀ a b c : Bit, a ≠ c → b ≠ c → a=b := by decide

private theorem aligned (h : bits y i = bits y (A.pair (prev i))) :
    fits (join A i) y ↔ fits A y := by
  let σ := Equiv.swap i (A.pair (prev i))
  have hs (j : Fin (2*n)) : bits y (σ j) = bits y j := by
    by_cases hj : j=i
    · simp [hj,σ,h]
    by_cases he : j=A.pair (prev i)
    · simp [he,σ,h]
    exact congrArg _ (Equiv.swap_apply_of_ne_of_ne hj he)
  constructor
  · intro hfit j
    have he := hfit (σ j)
    change bits y (σ (A.pair (σ (σ j)))) ≠ bits y (σ j) at he
    have hσ : σ (σ j) = j := Equiv.swap_apply_self _ _ _
    rwa [hσ,hs,hs] at he
  intro hfit j
  change bits y (σ (A.pair (σ j))) ≠ bits y j
  rw [hs]
  exact (hs j) ▸ hfit (σ j)

theorem fits.after (hy : fits A y) (hu : bits y (prev i) ≠ bits y i) :
    fits (join A i) y :=
  (aligned (bit_unique _ _ _ hu.symm (hy _))).mpr hy

theorem fits.before (hy : fits (join A i) y) (ha : bits y (A.pair i) ≠ bits y i) :
    fits A y := by
  have h := hy (A.pair i)
  rw [join_partners'] at h
  exact (aligned (bit_unique _ _ _ ha.symm h)).mp hy

/-- If the join closes no loop, exactly one old orientation contributes
to each allowed new orientation. -/
theorem orientation (hs : Exchanged y z i) (hu : bits y (prev i) ≠ bits y i)
    (ha : A.pair i ≠ prev i) :
    (fits (join A i) y ↔ fits A y ∨ fits A z) ∧ ¬(fits A y ∧ fits A z) := by
  have hb := hs.other ha (A.fixed i)
  refine ⟨⟨fun h => ?_,?_⟩,?_⟩
  · by_cases h' : bits y (A.pair i) = bits y i
    · right
      apply (h.swap hs (join_right A i)).before
      rw [hb,hs.right,h']
      exact hu.symm
    exact .inl (h.before h')
  · rintro (h|h)
    · exact h.after hu
    apply fits.swap _ hs.symm (join_right A i)
    exact h.after (by rw [hs.left,hs.right];exact hu.symm)
  rintro ⟨hy,hz⟩
  have h := hz i
  rw [hb,hs.right] at h
  exact hu (bit_unique _ _ _ h.symm (hy i).symm)

end Quench.Bethe.Pairings
end
