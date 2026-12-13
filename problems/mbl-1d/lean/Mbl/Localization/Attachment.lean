module

public import Mbl.Localization.BridgeSplit
public import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# Attaching external quantum systems

An exchange segment may interact with arbitrary external Hamiltonians
through two contact regions. Assign its energy to the two sides so
that each modified energy avoids the opposite contact. Their commutator
is then exactly the image of a commutator in the segment. This gives
control of energy transfer and of signals for all external dimensions,
all coupling strengths and all times.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Finset Mbl.Memory Mbl.Memory.Ising Mbl.Memory.ProductSystem
open scoped Matrix.Norms.L2Operator

namespace Bridge

variable {I : Type*} [Fintype I] [DecidableEq I] {D : Type*} [CStarAlgebra D]
    {φ : Spin.Operator I →⋆ₙₐ[ℂ] D} {L R : Finset I} {HL HR X Y : D}
    {G K B : Spin.Operator I} {C ε : ℝ}

/-- An external operator can interact with the segment only on a chosen
contact if it commutes with the algebra of the complementary sites. -/
def AtEnd (φ : Spin.Operator I →⋆ₙₐ[ℂ] D) (L : Finset I) (X : D) : Prop :=
  ∀ A : Spin.Operator I, OnSites (Finset.univ \ L) (A : Op (fun _ : I => Bool)) →
    Commute X (φ A)

/-- The external Hamiltonians can include the full contact interactions. -/
structure Attached (φ : Spin.Operator I →⋆ₙₐ[ℂ] D) (L R : Finset I) (HL HR : D) : Prop where
  left : IsSelfAdjoint HL
  right : IsSelfAdjoint HR
  separate : Commute HL HR
  leftEnd : AtEnd φ L HL
  rightEnd : AtEnd φ R HR

/-- Add the physical segment to the two external Hamiltonians. -/
def joined (φ : Spin.Operator I →⋆ₙₐ[ℂ] D) (G : Spin.Operator I) (HL HR : D) :=
  HL + HR + φ G

/-- An external energy is within a bounded amount of an approximately
conserved observable and its drift is controlled at every time. -/
structure EnergyBound (H S : D) (C ε : ℝ) : Prop where
  conserved : ∃ Q : D, IsSelfAdjoint Q ∧ ‖Q - S‖ ≤ C ∧ ‖H * Q - Q * H‖ ≤ ε
  drift : ∀ t : ℝ, ‖orbit H S t - S‖ ≤ 2 * C + |t| * ε

/-- Both external energies and signals across the segment are controlled
by the same commutator bound. -/
structure Barrier (φ : Spin.Operator I →⋆ₙₐ[ℂ] D) (L R : Finset I) (H HL HR : D)
    (C ε : ℝ) : Prop where
  leftEnergy : EnergyBound H HL C ε
  rightEnergy : EnergyBound H HR C ε
  signal : ∀ X Y : D, AtEnd φ L X → AtEnd φ R Y →
    Commute X Y → Commute HL Y → Commute HR X → ∀ t : ℝ,
    ‖orbit H X t * Y - Y * orbit H X t‖ ≤ 4 * t ^ 2 * ε * ‖X‖ * ‖Y‖

theorem energy_of_split {A B S : D} (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (hd : ‖A - S‖ ≤ C) (hc : ‖A * B - B * A‖ ≤ ε) :
    EnergyBound (A + B) S C ε := by
  have he : (A + B) * A - A * (A + B) = B * A - A * B := by
    rw [add_mul, mul_add]
    abel
  have h : ‖(A + B) * A - A * (A + B)‖ ≤ ε := by
    rw [he, norm_sub_rev]
    exact hc
  refine ⟨⟨A, ha, hd, h⟩, fun t => (motion_le (ha.add hb) S A t).trans ?_⟩
  rw [norm_sub_rev S A]
  gcongr

/-- All terms involving the external systems cancel from the energy
current, even when the contact interactions have arbitrarily large norm. -/
theorem Pieces.current (h : Pieces L R G K B C ε) (ha : Attached φ L R HL HR) :
    (HL + φ K) * (HR + φ B) - (HR + φ B) * (HL + φ K) = φ (K * B - B * K) := by
  simp only [map_sub, map_mul, add_mul, mul_add, ha.separate.eq,
    (ha.leftEnd B h.awayLeft).eq, (ha.rightEnd K h.awayRight).eq]
  abel

/-- A split yields a bound simultaneously for every observable on
either side. The constants do not depend on the external systems. -/
theorem Pieces.attach (h : Pieces L R G K B C ε) (ha : Attached φ L R HL HR) :
    Barrier φ L R (joined φ G HL HR) HL HR C ε := by
  have hj : joined φ G HL HR = (HL + φ K) + (HR + φ B) := by
    rw [joined, h.sum, map_add]
    abel
  have hk : IsSelfAdjoint (HL + φ K) := ha.left.add (h.leftHermitian.isSelfAdjoint.map φ)
  have hb : IsSelfAdjoint (HR + φ B) := ha.right.add (h.rightHermitian.isSelfAdjoint.map φ)
  have hc : ‖(HL + φ K) * (HR + φ B) - (HR + φ B) * (HL + φ K)‖ ≤ ε := by
    rw [h.current ha]
    exact (NonUnitalStarAlgHom.norm_apply_le φ _).trans h.commutator
  rw [hj]
  constructor
  · refine energy_of_split hk hb ?_ hc
    rw [add_sub_cancel_left]
    exact (NonUnitalStarAlgHom.norm_apply_le φ _).trans h.leftNorm
  · rw [add_comm (HL + φ K)]
    refine energy_of_split hb hk ?_ ?_
    · rw [add_sub_cancel_left]
      exact (NonUnitalStarAlgHom.norm_apply_le φ _).trans h.rightNorm
    · rw [norm_sub_rev]
      exact hc
  · intro X Y hx hy hxy hly hrx t
    refine (almost_commuting_signal hk hb hxy
      (hly.add_left (hy K h.awayRight).symm) (hrx.add_left (hx B h.awayLeft).symm) t).trans ?_
    gcongr

theorem HasSplit.attach (h : HasSplit L R G C ε) (ha : Attached φ L R HL HR) :
    Barrier φ L R (joined φ G HL HR) HL HR C ε := by
  obtain ⟨_, _, hp⟩ := h
  exact hp.attach ha

end Bridge

end Mbl.Localization
