import Kpz.ThermalState.FusionPath

/-!
# Symmetrizing an extra tensor factor with a row

For a vector already symmetric on a row, add the vector to all its
translates by a swap of an extra factor with a row position. This
gives the row symmetrization up to its integer normalization.
-/

noncomputable section

open Kpz.Lax Matrix Equiv Finset Kpz.Profile.Scatter
open scoped BigOperators ComplexOrder

namespace Kpz.ThermalState.Fusion

variable {d n b m : ℕ} {ψ : Cfg d n → ℂ}

def rowSum (p : Fin n) (B : Finset (Fin n)) (ψ : Cfg d n → ℂ) :=
  ψ + ∑ q ∈ B, swapAction p q ψ

variable {p : Fin n} {B : Finset (Fin n)}
  (hp : p ∉ B) (hs : ∀ i ∈ B, ∀ j ∈ B, swapAction i j ψ = ψ)

include hp hs

lemma rowSum_fixed {i : Fin n} (hi : i ∈ B) :
    swapAction p i (rowSum p B ψ) = rowSum p B ψ := by
  have hpi : i ≠ p := fun h => hp (h ▸ hi)
  unfold rowSum
  rw [← Finset.add_sum_erase B _ hi]
  funext w
  simp only [swapAction,Pi.add_apply,Finset.sum_apply]
  rw [← add_assoc,← add_assoc]
  congr 1
  · have he := congrFun (swap_twice p i ψ) w
    change ψ (w ∘ swap p i ∘ swap p i) = ψ w at he
    rw [show (w ∘ swap p i) ∘ swap p i = w ∘ swap p i ∘ swap p i by rfl,
      he,add_comm]
  · refine sum_congr rfl fun j hj => ?_
    obtain ⟨hji,hj⟩ := mem_erase.mp hj
    have he : swap p i * swap p j = swap p j * swap j i := by
      rw [← swap_mul_swap_mul_swap hpi hji.symm,← mul_assoc,← mul_assoc,
        Equiv.swap_mul_self,one_mul,Equiv.swap_comm i p]
    exact (congrArg (fun σ : Perm (Fin n) => ψ (w ∘ σ)) he).trans
      (congrFun (hs j hj i hi) (w ∘ swap p j))

lemma rowSum_norm :
    star (rowSum p B ψ) ⬝ᵥ rowSum p B ψ =
      (1+(B.card:ℂ)) * (star ψ ⬝ᵥ rowSum p B ψ) := by
  conv_lhs => lhs; arg 1; unfold rowSum
  rw [star_add,star_sum,add_dotProduct,sum_dotProduct,add_mul,one_mul]
  congr 1
  simp_rw [← swap_transfer]
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun i hi => by rw [rowSum_fixed hp hs hi]

lemma rowSum_nonneg :
    0 ≤ star ψ ⬝ᵥ rowSum p B ψ := by
  have hx := dotProduct_star_self_nonneg (rowSum p B ψ)
  rw [rowSum_norm hp hs] at hx
  have hc : (0:ℂ) < 1+B.card := by positivity
  rw [← inv_mul_cancel_left₀ hc.ne' (star ψ ⬝ᵥ rowSum p B ψ)]
  exact mul_nonneg (by positivity) hx

lemma rowSum_zero (he : star ψ ⬝ᵥ rowSum p B ψ = 0) : rowSum p B ψ = 0 := by
  apply dotProduct_star_self_eq_zero.mp
  rw [rowSum_norm hp hs,he,mul_zero]

end Kpz.ThermalState.Fusion
