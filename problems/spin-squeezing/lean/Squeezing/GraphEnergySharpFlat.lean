module

public import Squeezing.GraphEnergySharpFrame

@[expose] public section

/-!
# The common uniform spin profile

The same mode accounts for all spatially constant couplings. Its entropy
cost occurs only once per spin direction even when several interactions
have a nonzero uniform part.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Sharp
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

variable {N : ℕ}

def flat (N : ℕ) (_ : Unit) (_ : Fin N) : ℝ := (Real.sqrt N)⁻¹

theorem flat_prod (N : ℕ) (i j : Fin N) : flat N () i * flat N () j = uniform N i j := by
  rw [flat,flat,uniform_apply,←sq,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]

theorem flat_frame (hn : 0 < N) : Frame (flat N) 1 := by
  have he (i : Unit) : ∑ j, flat N i j ^ 2 = 1 := by
    have hN : (N:ℝ) ≠ 0 := by positivity
    simp only [flat,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _),Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ hN]
  refine ⟨he,fun x => ?_⟩
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (flat N ()) x
  rw [he] at hh
  simpa only [Fintype.sum_unique] using hh

end Squeezing.GraphEnergy.Sharp
