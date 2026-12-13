module

public import Mbl.Heisenberg.Assembly.Response

/-!
# Bare changes at a middle spin

A changed spin in a middle interval contributes its full field
difference to the gap, up to sign. The other spins in the same
interval contribute at most the sum of their field differences.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Windows

open Finset Matrix Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {Λ S : Finset ℤ}

def siteSign (s : Config Λ) (z : ℤ) : ℝ :=
  if hz : z ∈ Λ then Ising.spin (⟨z,hz⟩ : ↥Λ) s else 0

def siteResponse (s t : Config Λ) (x y : Sample) (z : ℤ) :=
  (x z-y z) * ((siteSign s z - siteSign t z)/2)

lemma sign_eval (s : Config Λ) (i : ↥Λ) :
    siteSign s i = if s i then 1 else -1 := by
  rw [siteSign,dite_eq_left i.property]
  rfl

lemma response_bound (s t : Config Λ) (x y : Sample) (z : ℤ) :
    |siteResponse s t x y z| ≤ |x z-y z| := by
  rw [siteResponse,abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  by_cases hz : z ∈ Λ
  · let i : ↥Λ := ⟨z,hz⟩
    change |(siteSign s i-siteSign t i)/2| ≤ 1
    rw [sign_eval,sign_eval]
    split_ifs <;> norm_num
  · simp [siteSign,hz]

lemma response_exact (s t : Config Λ) (x y : Sample) (i : ↥Λ) (h : s i ≠ t i) :
    |siteResponse s t x y i| = |x i-y i| := by
  rw [siteResponse,abs_mul,sign_eval,sign_eval]
  cases hs : s i <;> cases ht : t i <;> simp [hs,ht] at h ⊢
  norm_num

lemma bare_response (h : S ⊆ Λ) (s t : Config Λ) (x y : Sample) :
    (energy S 1 x (restrictConfig h s) - energy S 1 x (restrictConfig h t)) -
      (energy S 1 y (restrictConfig h s) - energy S 1 y (restrictConfig h t)) =
        ∑ z ∈ S, siteResponse s t x y z := by
  rw [energy,energy,energy,energy,← sum_sub_distrib,← sum_sub_distrib,
    ← sum_sub_distrib,← sum_coe_sort S]
  refine sum_congr rfl fun i _ => ?_
  rw [siteResponse,siteSign,siteSign,dite_eq_left (h i.property),dite_eq_left (h i.property)]
  change 1*x i/2*Ising.spin (siteInclusion h i) s -
      1*x i/2*Ising.spin (siteInclusion h i) t -
      (1*y i/2*Ising.spin (siteInclusion h i) s - 1*y i/2*Ising.spin (siteInclusion h i) t) =
    (x i-y i)*((Ising.spin (siteInclusion h i) s-Ising.spin (siteInclusion h i) t)/2)
  ring

variable {b : Grid} (w : Windows b) (σ : w.Choice) (s t : Config b.volume) (x y : Sample)

def middleResponse (k : ℤ) :=
  ∑ z ∈ w.middle k (σ k), siteResponse s t x y z

lemma middle_response (k : ℤ) (hk : k ∈ b.cells) :
    (w.middleEnergy k hk (σ k) x s - w.middleEnergy k hk (σ k) x t) -
      (w.middleEnergy k hk (σ k) y s - w.middleEnergy k hk (σ k) y t) =
        w.middleResponse σ s t x y k :=
  bare_response _ _ _ _ _

lemma middle_bound (k : ℤ) :
    |w.middleResponse σ s t x y k| ≤ variation (w.middle k (σ k)) x y :=
  (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => response_bound _ _ _ _ z)

lemma middle_lower (k : ℤ) (i : ↥b.volume) (hi : i.val ∈ w.middle k (σ k)) (ht : s i ≠ t i) :
    |x i-y i| ≤ |w.middleResponse σ s t x y k| + variation ((w.middle k (σ k)).erase i.val) x y := by
  rw [← response_exact s t x y i ht]
  exact (gap_component _ _ hi (siteResponse s t x y)).trans
    (add_le_add le_rfl (sum_le_sum fun z _ => response_bound _ _ _ _ z))

lemma middle_zero (k : ℤ) (hk : k ∈ b.cells) (h : ∀ i : ↥b.volume,
    i.val ∈ w.control σ k → s i = t i) : w.middleResponse σ s t x y k = 0 := by
  apply sum_eq_zero
  intro z hz
  let i : ↥b.volume := ⟨z,w.middle_volume k hk (σ k) hz⟩
  change siteResponse s t x y i = 0
  rw [siteResponse,sign_eval,sign_eval,h i (w.middle_controls k _ _ hz)]
  simp

end Mbl.Heisenberg.Rotation.Windows
