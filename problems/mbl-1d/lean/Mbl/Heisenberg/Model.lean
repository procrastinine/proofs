module

public import Mbl.Memory.Ising
public import Mbl.LateTime.Trace
public import Mathlib.Data.Int.Interval

/-!
# The random-field Heisenberg chain

A volume is any finite set of integer sites. Only nearest neighbours
that both belong to the set interact. In the basis of spin configurations
the exchange Sᵢ ⋅ Sᵢ₊₁ equals half the transposition minus a quarter of
the identity. This convention includes the diagonal Ising interaction.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.Memory.Ising Mbl.LateTime
open scoped Matrix.Norms.L2Operator

abbrev Config (Λ : Finset ℤ) := Bits (↥Λ)
abbrev Op (Λ : Finset ℤ) := Matrix (Config Λ) (Config Λ) ℂ

def box (n : ℕ) : Finset ℤ := Finset.Icc (-(n : ℤ)) n

/-- Pauli Z at a site, extended by zero off the volume. -/
def Z (Λ : Finset ℤ) (i : ℤ) : Op Λ :=
  if hi : i ∈ Λ then siteZ (⟨i, hi⟩ : ↥Λ) else 0

/-- The site transposition acts on spin configurations by precomposition. -/
def swapSites {Λ : Finset ℤ} (i j : ↥Λ) (s : Config Λ) : Config Λ :=
  s ∘ Equiv.swap i j

def swapOp {Λ : Finset ℤ} (i j : ↥Λ) : Op Λ :=
  Matrix.of fun s r => if swapSites i j s = r then 1 else 0

/-- Unit exchange, with open boundary conditions. -/
def exchange (Λ : Finset ℤ) (i : ℤ) : Op Λ :=
  if h : i ∈ Λ ∧ i + 1 ∈ Λ then
    (1 / 2 : ℂ) • swapOp (⟨i, h.1⟩ : ↥Λ) ⟨i + 1, h.2⟩ - (1 / 4 : ℂ) • (1 : Op Λ)
  else 0

/-- Equation (1.1). The dimensionless fields are sampled on the whole line. -/
def H (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) : Op Λ :=
  ∑ i ∈ Λ, (exchange Λ i + ((W * ω i / 2 : ℝ) : ℂ) • Z Λ i)

/-- The infinite-temperature two-site correlation in a single sample. -/
def finiteCorr (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (i j : ℤ) (t : ℝ) : ℝ :=
  normalizedTrace (Z Λ i * orbit (H Λ W ω) (Z Λ j) t)

/-- The wall has all spins up at sites at most x, and all others down. -/
def wall (Λ : Finset ℤ) (x : ℤ) : Config Λ := fun i => decide (i.val ≤ x)

def count (Λ : Finset ℤ) (x : ℤ) (s : Config Λ) : ℝ :=
  ∑ i : ↥Λ, if i.val ≤ x ∧ s i = true then 1 else 0

/-- Born probability of seeing at least a down spins on the left. -/
def wallTail (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (x : ℤ) (t a : ℝ) : ℝ :=
  ∑ s : Config Λ, if a ≤ count Λ x (wall Λ x) - count Λ x s then
    Complex.normSq (propagator (H Λ W ω) (-t) s (wall Λ x)) else 0

variable {Λ : Finset ℤ}

@[simp] theorem swapSites_swapSites (i j : ↥Λ) (s : Config Λ) :
    swapSites i j (swapSites i j s) = s := by
  funext k
  simp [swapSites]

theorem swapSites_eq_iff (i j : ↥Λ) (s r : Config Λ) :
    swapSites i j s = r ↔ s = swapSites i j r :=
  ⟨fun h => by rw [← h, swapSites_swapSites], fun h => by rw [h, swapSites_swapSites]⟩

theorem swapOp_mul (i j : ↥Λ) (A : Op Λ) (s r : Config Λ) :
    (swapOp i j * A) s r = A (swapSites i j s) r := by
  simp [Matrix.mul_apply, swapOp, ite_mul]

theorem mul_swapOp (i j : ↥Λ) (A : Op Λ) (s r : Config Λ) :
    (A * swapOp i j) s r = A s (swapSites i j r) := by
  simp [Matrix.mul_apply, swapOp, swapSites_eq_iff i j _ r, mul_ite]

theorem swapOp_sq (i j : ↥Λ) : swapOp i j * swapOp i j = 1 := by
  ext s r
  rw [swapOp_mul]
  simp [swapOp, Matrix.one_apply]

theorem swapOp_selfAdjoint (i j : ↥Λ) : IsSelfAdjoint (swapOp i j) := by
  ext s r
  simp only [star_eq_conjTranspose, conjTranspose_apply, swapOp, Matrix.of_apply,
    swapSites_eq_iff i j r s, eq_comm (a := r)]
  split <;> simp

theorem swapOp_unitary (i j : ↥Λ) : swapOp i j ∈ unitary (Op Λ) := by
  rw [Unitary.mem_iff, (swapOp_selfAdjoint i j).star_eq, swapOp_sq]
  exact ⟨rfl, rfl⟩

theorem Z_selfAdjoint (Λ : Finset ℤ) (i : ℤ) : IsSelfAdjoint (Z Λ i) := by
  unfold Z
  split
  · exact (siteZ_hermitian _).isSelfAdjoint
  · exact IsSelfAdjoint.zero _

theorem Z_sq {i : ℤ} (hi : i ∈ Λ) : Z Λ i * Z Λ i = 1 := by
  rw [Z, dite_eq_left hi, siteZ_sq]

theorem Z_norm_le (Λ : Finset ℤ) (i : ℤ) : ‖Z Λ i‖ ≤ 1 := by
  by_cases h : i ∈ Λ
  · have hu : Z Λ i ∈ unitary (Op Λ) := by
      rw [Unitary.mem_iff, (Z_selfAdjoint Λ i).star_eq, Z_sq h]
      exact ⟨rfl, rfl⟩
    exact (CStarRing.norm_of_mem_unitary hu).le
  · simp [Z, h]

theorem exchange_selfAdjoint (Λ : Finset ℤ) (i : ℤ) : IsSelfAdjoint (exchange Λ i) := by
  unfold exchange
  split
  · rw [isSelfAdjoint_iff, star_sub, star_smul, star_smul, (swapOp_selfAdjoint _ _).star_eq]
    simp
  · exact IsSelfAdjoint.zero _

theorem exchange_norm_le (Λ : Finset ℤ) (i : ℤ) : ‖exchange Λ i‖ ≤ 1 := by
  unfold exchange
  split
  · apply (norm_sub_le _ _).trans
    rw [norm_smul, norm_smul, CStarRing.norm_of_mem_unitary (swapOp_unitary _ _)]
    norm_num
  · simp

theorem H_selfAdjoint (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) : IsSelfAdjoint (H Λ W ω) := by
  rw [isSelfAdjoint_iff, H, star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_add, (exchange_selfAdjoint _ _).star_eq, star_smul, (Z_selfAdjoint _ _).star_eq]
  simp

end Mbl.Heisenberg
