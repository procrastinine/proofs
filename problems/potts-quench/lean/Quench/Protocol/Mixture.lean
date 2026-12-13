module

public import Quench.Protocol.Domination

/-!
# Entropy under finite mixing

The excess of the mean relative entropy over that of the mixture
lies between zero and the entropy of the mixing probabilities.
The estimate also applies to components of weight zero.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

namespace State

variable {J H K : Type*} [Fintype J] [Fintype K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {σ ρ : State J H} {A : K → State J H} {p : K → ℝ}

structure Mixture (σ : State J H) (p : K → ℝ) (A : K → State J H) : Prop where
  nonnegative : ∀ k, 0 ≤ p k
  total : ∑ k, p k = 1
  diagonal : ∀ x, σ.diagonal x = ∑ k, p k * (A k).diagonal x

theorem Mixture.dominates (h : Mixture σ p A) (k : K) : σ.Dominates (A k) (p k) := by
  intro x
  rw [h.diagonal]
  exact Finset.single_le_sum (f := fun j => p j * (A j).diagonal x)
    (fun j _ => mul_nonneg (h.nonnegative j) ((A j).diagonal_nonneg x)) (Finset.mem_univ k)

theorem Mixture.logMean (h : Mixture σ p A) (ρ : State J H) :
    σ.logMean ρ = ∑ k, p k * (A k).logMean ρ := by
  simp only [State.logMean,h.diagonal,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

theorem Mixture.identity (h : Mixture σ p A) (ρ : State J H) :
    (∑ k, p k * (A k).relative ρ) = σ.relative ρ + ∑ k, p k * (A k).relative σ := by
  simp only [relative,h.logMean ρ,h.logMean σ,mul_sub,Finset.sum_sub_distrib]
  ring

theorem Mixture.convex (h : Mixture σ p A) (ρ : State J H) :
    σ.relative ρ ≤ (∑ k, p k * (A k).relative ρ) := by
  rw [h.identity]
  apply le_add_of_nonneg_right
  refine Finset.sum_nonneg fun k _ => ?_
  rcases (h.nonnegative k).eq_or_lt with hk|hk
  · simp [← hk]
  exact mul_nonneg hk.le (((h.dominates k).supported hk).relative_nonneg)

theorem Mixture.upper (h : Mixture σ p A) (ρ : State J H) :
    (∑ k, p k * (A k).relative ρ) ≤ σ.relative ρ + ∑ k, p k * (-Real.log (p k)) := by
  rw [h.identity]
  apply add_le_add le_rfl
  refine Finset.sum_le_sum fun k _ => ?_
  rcases (h.nonnegative k).eq_or_lt with hk|hk
  · simp [← hk]
  exact mul_le_mul_of_nonneg_left ((h.dominates k).relative_le hk) hk.le

theorem mixing_entropy (hp : ∀ k, 0 ≤ p k) (hs : ∑ k, p k = 1) :
    (∑ k, p k * (-Real.log (p k))) ≤ Real.log (Fintype.card K) := by
  obtain ⟨k,_,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hs.trans_ne one_ne_zero)
  have hn : 0 < (Fintype.card K : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨k⟩)
  let N : ℝ := Fintype.card K
  have hu (j : K) :
      p j * (-Real.log (p j)) ≤ N⁻¹ - p j + p j * Real.log N := by
    rcases (hp j).eq_or_lt with hj|hj
    · simp [← hj,N]
    have hN : 0 < N := hn
    have hl := Real.log_le_sub_one_of_pos (div_pos (inv_pos.mpr hN) hj)
    rw [Real.log_div (inv_pos.mpr hN).ne' hj.ne',Real.log_inv] at hl
    have ht := mul_le_mul_of_nonneg_right hl hj.le
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ hj.ne'] at ht
    linarith
  apply (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hu j)).trans
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,hs,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  unfold N
  rw [mul_inv_cancel₀ hn.ne',sub_self,zero_add,one_mul]

theorem Mixture.component (h : Mixture σ p A) (hρ : ρ.Faithful) (k : K) :
    p k * (A k).relative ρ ≤ σ.relative ρ + Real.log (Fintype.card K) := by
  apply (Finset.single_le_sum (f := fun j => p j * (A j).relative ρ)
    (fun j _ => mul_nonneg (h.nonnegative j) (hρ.supported _).relative_nonneg)
    (Finset.mem_univ k)).trans
  exact (h.upper ρ).trans (add_le_add le_rfl (mixing_entropy h.nonnegative h.total))

end State

end Quench.Protocol
end
