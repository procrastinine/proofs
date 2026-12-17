import Kpz.ThermalState.FusionMixedSwap

/-!
# The sum of all transpositions as a central operator
-/

noncomputable section

open Kpz.Lax Matrix Equiv Finset Kpz.Profile.Scatter
open scoped BigOperators ComplexOrder

namespace Kpz.ThermalState.Fusion

variable {d n b m : ℕ} {ψ : Cfg d n → ℂ}

def allSwaps (d n : ℕ) : (Cfg d n → ℂ) →ₗ[ℂ] (Cfg d n → ℂ) :=
  ∑ p : Fin n, ∑ q : Fin n, relabel (swap p q)

lemma allSwaps_apply (ψ : Cfg d n → ℂ) :
    allSwaps d n ψ = ∑ p : Fin n, ∑ q, relabel (swap p q) ψ := by
  simp only [allSwaps,LinearMap.sum_apply]

lemma allSwaps_central (σ : Perm (Fin n)) (ψ : Cfg d n → ℂ) :
    allSwaps d n (relabel σ ψ) = relabel σ (allSwaps d n ψ) := by
  simp only [allSwaps_apply,map_sum]
  refine Fintype.sum_equiv σ.symm _ _ fun p => ?_
  refine Fintype.sum_equiv σ.symm _ _ fun q => ?_
  rw [← relabel_mul,Equiv.swap_mul_eq_mul_swap,relabel_mul]
  rfl

lemma allSwaps_rows (ψ : Cfg d (b*m) → ℂ) :
    allSwaps d (b*m) (inRows ψ) = inRows (allSwaps d (b*m) ψ) := by
  simp only [inRows,block_apply,map_sum,map_smul,allSwaps_central]

lemma allSwaps_murphy (ψ : Cfg d n → ℂ) :
    allSwaps d n ψ = (2:ℂ) • (∑ p, murphy p ψ) + (n:ℂ) • ψ := by
  let f (p q : Fin n) := if q < p then swapAction p q ψ else 0
  have he (p q : Fin n) :
      relabel (swap p q) ψ = f p q + f q p + (if p = q then ψ else 0) := by
    rcases lt_trichotomy p q with h|h|h
    · rw [Equiv.swap_comm p q]
      simp [f,h,h.not_gt,h.ne]
      rfl
    · subst q
      simp [f]
      rfl
    · simp [f,h,h.not_gt,h.ne']
      rfl
  have hm (p : Fin n) : ∑ q, f p q = murphy p ψ := by
    rw [murphy,show Iio p = univ.filter (· < p) by ext; simp,Finset.sum_filter]
  have hf : ∑ p, ∑ q, f q p = ∑ q, ∑ p, f q p := Finset.sum_comm
  simp only [allSwaps_apply,he,sum_add_distrib]
  rw [hf,two_smul]
  simp only [hm,Finset.sum_ite_eq,mem_univ,ite_true,Finset.sum_const,card_univ,
    Fintype.card_fin,Nat.cast_smul_eq_nsmul]

end Kpz.ThermalState.Fusion
