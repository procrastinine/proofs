module

public import Squeezing.PolarizedThermal

@[expose] public section

/-!
# A repeated antiferromagnetic bond

After relabeling, every 64-site cell contains a single bond of strength −2.
The first n labels select one endpoint of each bond, so the same cut
witnesses the strict energy decrease in every volume.
-/

noncomputable section
namespace Squeezing.Dimers

def left (n : ℕ) (i : Fin n) : Fin (64*n) := ⟨i.val,by omega⟩
def right (n : ℕ) (i : Fin n) : Fin (64*n) := ⟨n+i.val,by omega⟩
def weight (n : ℕ) (_ : Fin n) : ℝ := -2

theorem favorable (n : ℕ) : Polarized.favorable (left n) (right n) (weight n) := by
  refine ⟨n, by omega, ?_⟩
  have hl (i : Fin n) : HybridMatch.spins (64*n) n (left n i) = false := by
    simp [HybridMatch.spins,ThermalMatch.prefixSigns,left]
  have hr (i : Fin n) : HybridMatch.spins (64*n) n (right n i) = true := by
    simp [HybridMatch.spins,ThermalMatch.prefixSigns,right]
  simp [HybridMatch.cut,hl,hr,weight]
  linarith

theorem mass (n : ℕ) : Polarized.negativeMass (weight n) ≤ ((64*n:ℕ):ℝ)/32 := by
  norm_num [Polarized.negativeMass,weight,max_def]
  linarith

theorem absolute (n : ℕ) : (∑ e, |weight n e|) ≤ (1/32 : ℝ)*((64*n:ℕ):ℝ) := by
  norm_num [weight]
  linarith

end Squeezing.Dimers
