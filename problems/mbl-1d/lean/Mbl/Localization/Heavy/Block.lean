module

public import Mbl.Localization.Heavy.Generator

/-!
# Decoupling one field block

Take S large enough for all interactions meeting the distinguished
field and T large enough for all terms meeting S. The local rotation
turns the Hamiltonian into a matrix preserving each field energy,
with a controlled remainder on T. No bound involves the dimension,
the norm of the field itself, or the norm of the exterior.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Heavy

open Matrix Finset Mbl.Memory Mbl.Memory.ProductSystem Mbl.Memory.Ising
open scoped Matrix.Norms.L2Operator ComplexConjugate Topology


variable {I : Type*} [DecidableEq I] [Fintype I]
    {σ : I → Type*} [∀ i, Fintype (σ i)] [∀ i, DecidableEq (σ i)]
    {S T : Finset I} {D : Config σ → ℝ} {B K F : Op σ} {δ : ℝ}

/-- A decomposition H = D + K + F. The interaction B is included
in K and accounts for every transition between distinct levels of D. -/
structure Block (S T : Finset I) (D : Config σ → ℝ) (B K F : Op σ) (δ : ℝ) : Prop where
  nested : S ⊆ T
  field : FieldOn D S
  spacing : Spacing D δ
  positive : 0 < δ
  interaction : OnSites S B
  buffer : OnSites T K
  exterior : ∀ X : Op σ, OnSites S X → Commute X F
  preserves : Commute (realDiag D) (K - B)
  hermitian : B.IsHermitian
  total : (realDiag D + K + F).IsHermitian

/-- The Hamiltonian after suppressing exactly those matrix elements
which change the energy of the distinguished field. -/
def split (D : Config σ → ℝ) (B K F : Op σ) := realDiag D + K + F - transitions D B

/-- Upper bound on the error of the local rotation. -/
def splitCost (δ : ℝ) (B K : Op σ) := 2 * (2 / δ * ‖B‖) * (2*‖B‖ + ‖K‖)

namespace Block

variable (h : Block S T D B K F δ)
include h

lemma split_hermitian : (split D B K F).IsHermitian :=
  h.total.sub (transitions_hermitian D h.hermitian)

lemma exterior_field : Commute (realDiag D) F :=
  h.exterior _ (onSites_diagonal h.field)

lemma exterior_generator : Commute (generator D B) F :=
  h.exterior _ (generator_local h.field h.interaction)

/-- The ideal Hamiltonian preserves every sector of the large field. -/
theorem split_commutes : Commute (realDiag D) (split D B K F) := by
  have hp : Commute (realDiag D) (invariantPart 1 D B) :=
    invariantPart_commute (one_mem _) (by simp [coords]) _
  have he : split D B K F = realDiag D + (K-B) + F + invariantPart 1 D B := by
    unfold split transitions
    abel
  rw [he]
  exact (((Commute.refl _).add_right h.preserves).add_right h.exterior_field).add_right hp

lemma unitary : propagator (generator D B) 1 ∈ _root_.unitary (Op σ) :=
  propagator_unitary (generator_hermitian D h.hermitian).isSelfAdjoint _

lemma support : OnSites S (propagator (generator D B) 1) :=
  supported_rotation (generator_local h.field h.interaction)

theorem distance : ‖propagator (generator D B) 1 - 1‖ ≤ 2 / δ * ‖B‖ :=
  (rotation_size (generator_hermitian D h.hermitian).isSelfAdjoint).trans
    (generator_norm h.spacing h.positive B)

/-- Both the rotation and the remainder have exact finite support. -/
theorem error_support :
    OnSites T (orbit (generator D B) (realDiag D + K + F) 1 - split D B K F) := by
  have he : orbit (generator D B) (realDiag D + K + F) 1 =
      orbit (generator D B) (realDiag D + K) 1 + F := by
    conv_rhs => rhs; rw [← orbit_eq_of_commute
      (generator_hermitian D h.hermitian).isSelfAdjoint h.exterior_generator 1]
    simp only [orbit, mixedOrbit, mul_add, add_mul]
  rw [he, split, add_sub_assoc, sub_sub_eq_add_sub, add_assoc, add_comm F,
    ← add_assoc, add_sub_add_right_eq_sub]
  have hg := (generator_local h.field h.interaction).mono h.nested
  have hh := ((onSites_diagonal h.field).mono h.nested).add h.buffer
  exact (supported_orbit hg hh).add
    (((transitions_local h.field h.interaction).mono h.nested).sub hh)

theorem error :
    ‖orbit (generator D B) (realDiag D + K + F) 1 - split D B K F‖ ≤ splitCost δ B K := by
  refine (split_error (generator_hermitian D h.hermitian).isSelfAdjoint
    (generator_equation D B) h.exterior_generator K).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (generator_norm h.spacing h.positive B)
    (by positivity)) (add_le_add (transitions_norm D B) le_rfl) (by positivity)
    (by have := h.positive; positivity)

/-- Comparison for every real time. Only the remainder cost grows with time. -/
theorem dynamics (t : ℝ) :
    ‖propagator (realDiag D + K + F) t - propagator (split D B K F) t‖ ≤
      2 * (2 / δ * ‖B‖) + |t| * splitCost δ B K :=
  (rotated_dynamics (generator_hermitian D h.hermitian).isSelfAdjoint h.total.isSelfAdjoint
    h.split_hermitian.isSelfAdjoint t).trans (add_le_add
      (mul_le_mul_of_nonneg_left (generator_norm h.spacing h.positive B) (by positivity))
      (mul_le_mul_of_nonneg_left h.error (abs_nonneg _)))

end Block

end Mbl.Localization.Heavy
