module

public import Quench.Potts.BulkCost

/-!
# Finite-size bounds for periodic Potts energies

The energy per site and the energy of inserting one site bound the
thermodynamic energy density from below and above. The same inequalities
hold for the temperature-dependent free energy.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts

open Matrix Filter Topology

namespace Vacuum

variable {J C : Type*} [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C] [Nonempty C]
  {s : Equiv.Perm J} (Ω : Vacuum s C)

theorem generator_nonneg : 0 ≤ Ω.value (G s) := by
  have h : ∀ i, 0 ≤ (G s *ᵥ Ω.x) i := fun _ =>
    sum_nonneg fun j _ => mul_nonneg (G_nonneg s _ j) (Ω.pos j).le
  obtain ⟨i⟩ := (inferInstance : Nonempty (J → C))
  specialize h i
  rw [Ω.generator, Pi.smul_apply, smul_eq_mul] at h
  exact nonneg_of_mul_nonneg_left h (Ω.pos i)

theorem energy_le (Y : Vacuum s C) : Ω.energy ≤ Y.energy := by
  have h := Ω.ground Y.x
  rw [Y.stationary, dotProduct_smul, smul_eq_mul] at h
  exact (mul_le_mul_iff_left₀ Y.norm_pos).mp h

theorem energy_unique (Y : Vacuum s C) : Ω.energy = Y.energy :=
  le_antisymm (Ω.energy_le Y) (Y.energy_le Ω)

end Vacuum

variable (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C]

def ringVacuum (n : ℕ) : Vacuum (finRotate n) C := Classical.choice (vacuum_exists _)

def ringEnergy : RingCost where
  cost n := (ringVacuum C n).energy
  concave n h := Vacuum.energy_concave h (ringVacuum C n) (ringVacuum C _) (ringVacuum C _)
  double n h := by
    have he := Vacuum.energy_multiples h (by decide : 0 < 2) (ringVacuum C n) (ringVacuum C _)
    rw [← two_mul n]
    simpa only [Nat.cast_ofNat] using he
  bound := by
    refine ⟨2, fun n _ => ?_⟩
    rw [Vacuum.energy, Fintype.card_fin]
    exact sub_le_self _ (ringVacuum C n).generator_nonneg

def bulkEnergy : ℝ := (ringEnergy C).bulk

variable {C} {n : ℕ}

theorem Vacuum.energy_as_cost (Ω : Vacuum (finRotate n) C) : Ω.energy = (ringEnergy C).cost n :=
  Ω.energy_unique (ringVacuum C n)

theorem Vacuum.energy_ceiling (h : 0 < n) (Ω : Vacuum (finRotate n) C) :
    Ω.energy ≤ n * bulkEnergy C := by
  rw [Ω.energy_as_cost]
  exact (ringEnergy C).upper h

theorem Vacuum.insertion_floor (h : 0 < n) (Ω : Vacuum (finRotate n) C)
    (Y : Vacuum (finRotate (n+1)) C) : bulkEnergy C ≤ Y.energy - Ω.energy := by
  rw [Ω.energy_as_cost, Y.energy_as_cost]
  exact (ringEnergy C).lower h

theorem Vacuum.energy_limit (Y : ∀ n, Vacuum (finRotate n) C) :
    Tendsto (fun n : ℕ => (Y n).energy / n) atTop (𝓝 (bulkEnergy C)) := by
  simp only [Vacuum.energy_as_cost]
  exact (ringEnergy C).limit

theorem Vacuum.insertion_limit (Y : ∀ n, Vacuum (finRotate n) C) :
    Tendsto (fun n : ℕ => (Y (n+1)).energy - (Y n).energy) atTop (𝓝 (bulkEnergy C)) := by
  simp only [Vacuum.energy_as_cost]
  exact (ringEnergy C).increment_limit

end Quench.Potts
