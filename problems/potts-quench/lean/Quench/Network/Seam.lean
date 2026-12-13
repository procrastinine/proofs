module

public import Quench.Network.Sources

/-!
# The least eigenvalue with an arbitrary nonzero colour twist
-/

@[expose] public section
noncomputable section

open Finset

namespace Quench.FK.Network.Fourier

open scoped Classical
open Potts Matrix Filter Topology

variable {J E : Type*} {Q : ℕ} [NeZero Q] [Fintype J] [DecidableEq J]
local notation "R" => ZMod Q
local notation "X" => J → R


variable [Fintype E] [DecidableEq E] (P : Network J E)
local notation "Y" => E → R

variable (τ : Equiv.Perm J)

/-- On the ring only the sum of all changes of colour around
the boundary matters to the first energy. The bond ending at j
favours b(τ⁻¹ j) = b j + k j. -/
def twisted (k : X) : Matrix (X) (X) ℝ := fun b a =>
  ∑ j, ((2 - q R * δ (a j + k j) (a (τ.symm j))) * δ b a - recolour j b a)

omit [NeZero Q] in
theorem uniform_divergence (b : X) (j : J) :
    divergence (uniform τ) b j = b j - b (τ.symm j) := by
  simp only [divergence,move,uniform,Finset.sum_apply,Pi.sub_apply,sum_sub_distrib]
  have ha : ∑ i, (Pi.single i (b i) : X) j = b j := by
    rw [sum_eq_single j]
    · simp
    · exact fun i _ hi => Pi.single_eq_of_ne hi.symm _
    · simp
  rw [ha,sum_eq_single (τ.symm j)]
  · simp
  · intro i _ hi
    exact Pi.single_eq_of_ne (fun h => hi (by rw [h,Equiv.symm_apply_apply])) _
  · simp

theorem twisted_eq (k : X) :
    twisted τ k = edgeHamiltonian (uniform τ) k := by
  ext b a
  have hf (i) : (uniform τ).field i = 1 := rfl
  have hx (i) : (uniform τ).exchange i = 1 := rfl
  simp only [twisted,edgeHamiltonian,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply,edgeGenerator,shift,fieldWeight,hf,hx,one_mul]
  by_cases h : b = a
  · subst b
    have hδ (j : J) :
        δ ((k + divergence (uniform τ) a) j) 0 = δ (a j+k j) (a (τ.symm j)) := by
      rw [Pi.add_apply,uniform_divergence,← add_sub_assoc,add_comm (k j)]
      simp only [δ,sub_eq_zero]
    simp only [hδ,δ_self,ite_true,mul_one,one_mul,sum_sub_distrib,
      sum_const,card_univ,nsmul_eq_mul]
    ring
  simp [δ,h]

theorem twisted_energies {n : ℕ} [NeZero n] (hq : 2 ≤ Q) :
    ∃ a b : ℝ, IsLeast (realLevels (Potts.H (C := R) (finRotate n))) a ∧
      IsLeast {e | a < e ∧ e ∈ realLevels (Potts.H (C := R) (finRotate n))} b ∧
      ∀ k : Fin n → R, IsLeast (realLevels (twisted (finRotate n) k))
        (if ∑ j, k j = 0 then a else b) := by
  obtain ⟨a,b,ha,hb,h⟩ := source_energy (ring_connected n) (fun _ => one_pos) hq
  refine ⟨a,b,?_,?_,fun k => ?_⟩
  · simpa only [isLevel,uniform_H,realLevels] using ha
  · simpa only [isLevel,uniform_H,realLevels,Set.mem_ofPred_eq] using hb
  rw [twisted_eq]
  exact h k


theorem twisted_zero :
    twisted τ (0:X) = Potts.H (C := R) τ := by
  ext b a
  simp only [twisted,Potts.H,Pi.zero_apply,add_zero,Finset.sum_sub_distrib]
  refine congrArg (· - ∑ j, recolour j b a) ?_
  rw [← Equiv.sum_comp τ (fun j => (2 - q R * δ (a j) (a (τ.symm j))) * δ b a)]
  simp only [Equiv.symm_apply_apply]
  exact sum_congr rfl fun j _ => by rw [δ_symm (a (τ j)) (a j)]
end Quench.FK.Network.Fourier
end
