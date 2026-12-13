module

public import Mbl.Localization.Attachment
public import Mbl.Memory.Inclusion

/-!
# Two arbitrary interacting regions on a physical spin system

Within a finite product of local state spaces choose a segment of
two-state sites, and let it have an exchange Hamiltonian. Two disjoint
regions of the full system may include contacts at the corresponding
ends. Arbitrary interactions inside either region, including to its
contact sites, affect neither the bound on energy flow nor the bound on
signals through the segment.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Finset Mbl.Memory Mbl.Memory.Ising Mbl.Memory.ProductSystem
open scoped Matrix.Norms.L2Operator

namespace Bridge

variable {I J : Type*} {σ : J → Type*} {e : I ↪ J}
    {L R : Finset I} {A B : Finset J} {C ε : ℝ}

/-- Two disjoint regions of the physical system touching only the
specified contact sites of the segment. -/
structure Contacts (e : I ↪ J) (L R : Finset I) (A B : Finset J) : Prop where
  separate : Disjoint A B
  left : ∀ i, e i ∈ A → i ∈ L
  right : ∀ i, e i ∈ B → i ∈ R

theorem Contacts.swap (h : Contacts e L R A B) : Contacts e R L B A :=
  ⟨h.separate.symm, h.right, h.left⟩

variable [Fintype I] [DecidableEq I] {G : Spin.Operator I}

theorem HasSplit.swap (h : HasSplit L R G C ε) : HasSplit R L G C ε := by
  obtain ⟨K, B, hk⟩ := h
  refine ⟨B, K, hk.sum.trans (add_comm _ _), hk.rightHermitian, hk.leftHermitian,
    hk.awayLeft, hk.awayRight, hk.rightNorm, hk.leftNorm, ?_⟩
  rw [norm_sub_rev]
  exact hk.commutator

variable [Fintype J] [DecidableEq J] [∀ j, Fintype (σ j)] [∀ j, DecidableEq (σ j)]
    {HL HR X Y : Op σ}

/-- Microscopic tensor support at one end implies the algebraic
condition for attachment. -/
theorem atEnd_of_support (u : ∀ i, Bool ≃ σ (e i)) (h : ∀ i, e i ∈ A → i ∈ L)
    (hx : OnSites A X) : AtEnd (includeSites e (τ := fun _ => Bool) u) L X := by
  intro K hk
  apply hx.commute (hk.includeSites e u)
  refine Finset.disjoint_left.mpr fun j hj hj' => ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj'
  exact (Finset.mem_sdiff.mp hi).2 (h i hj)

theorem Contacts.attach (h : Contacts e L R A B) (u : ∀ i, Bool ≃ σ (e i))
    (hl : HL.IsHermitian) (hr : HR.IsHermitian)
    (ha : OnSites A HL) (hb : OnSites B HR) :
    Attached (includeSites e (τ := fun _ => Bool) u) L R HL HR :=
  ⟨hl.isSelfAdjoint, hr.isSelfAdjoint, ha.commute hb h.separate,
    atEnd_of_support u h.left ha, atEnd_of_support u h.right hb⟩

/-- Bound all signals sent from a region to another, simultaneously
over times and local observables. -/
def SignalBound (H : Op σ) (A B : Finset J) (ε : ℝ) : Prop :=
  ∀ X Y, OnSites A X → OnSites B Y → ∀ t : ℝ,
    ‖orbit H X t * Y - Y * orbit H X t‖ ≤ 4 * t ^ 2 * ε * ‖X‖ * ‖Y‖

/-- Energy and information transport bounds in both directions. -/
structure Insulates (H HL HR : Op σ) (A B : Finset J) (C ε : ℝ) : Prop where
  leftEnergy : EnergyBound H HL C ε
  rightEnergy : EnergyBound H HR C ε
  forward : SignalBound H A B ε
  backward : SignalBound H B A ε

theorem HasSplit.signal (h : HasSplit L R G C ε) (u : ∀ i, Bool ≃ σ (e i))
    (hc : Contacts e L R A B) (hl : HL.IsHermitian) (hr : HR.IsHermitian)
    (ha : OnSites A HL) (hb : OnSites B HR) :
    SignalBound (joined (includeSites e (τ := fun _ => Bool) u) G HL HR) A B ε := by
  intro X Y hx hy
  exact (h.attach (hc.attach u hl hr ha hb)).signal X Y
    (atEnd_of_support u hc.left hx) (atEnd_of_support u hc.right hy)
    (hx.commute hy hc.separate) (ha.commute hy hc.separate) (hb.commute hx hc.separate.symm)

/-- An exchange segment shields two arbitrary many-body Hamiltonians.
The Hamiltonians may act on all sites in their regions including their
respective contact sites. The constants depend only on the segment. -/
theorem HasSplit.physical (h : HasSplit L R G C ε) (u : ∀ i, Bool ≃ σ (e i))
    (hc : Contacts e L R A B) (hl : HL.IsHermitian) (hr : HR.IsHermitian)
    (ha : OnSites A HL) (hb : OnSites B HR) :
    Insulates (joined (includeSites e (τ := fun _ => Bool) u) G HL HR) HL HR A B C ε := by
  have hh := h.attach (hc.attach u hl hr ha hb)
  refine ⟨hh.leftEnergy, hh.rightEnergy, h.signal u hc hl hr ha hb, ?_⟩
  rw [joined, add_comm HL HR]
  exact h.swap.signal u hc.swap hr hl hb ha

end Bridge

end Mbl.Localization
