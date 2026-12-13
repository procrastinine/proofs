module

public import Quench.Network.Certificate

/-!
# Probability of a connected slab in the independent completion
-/

@[expose] public section
noncomputable section

open Finset

namespace Quench.FK.Network.Slab

open scoped Classical
open Potts Matrix Filter Topology

variable {J E C : Type*} {n L K m r : ℕ} {d : ℝ}

variable (P : Network J E) (C : Type*) [Fintype C] [Nonempty C] (hd : 0 < d)

theorem vcoin (j : J) (t : Fin n) :
    (model P C hd n).coin (t,.inl j) = (1 + q C * P.jump d j)⁻¹ := by
  change (P.jump d j)⁻¹ / (q C + (P.jump d j)⁻¹) = _
  have := P.jump_pos hd j
  have hq : 0 < q C := by unfold q; positivity
  field_simp
  ring

theorem hcoin (e : E) (t : Fin n) :
    1 - (model P C hd n).coin (t,.inr e) = (1 + d * P.exchange e)⁻¹ := by
  change 1 - d * (P.exchange e * q C) / (q C + d * (P.exchange e * q C)) = _
  have := P.exchange_nonneg e
  have hq : 0 < q C := by unfold q; positivity
  field_simp
  ring

variable [Fintype J]

theorem vprob (h : L+K ≤ n) (j : J) :
    (model P C hd n).coins.mean ⊥ (bundle n L K (.inl j)) (test P n L K (.inl j)) =
      ((1 + q C * P.jump d j)⁻¹)^K := by
  change (model P C hd n).coins.mean ⊥ (bundle n L K (.inl j))
    (fun ω => if bundle n L K (.inl j) ⊆ ω then 1 else 0) = _
  rw [Model.all_on]
  simp only [bundle,prod_product,prod_singleton,vcoin,prod_const,window_size h]

theorem hprob (h : L+K ≤ n) (e : E) :
    (model P C hd n).coins.mean ⊥ (bundle n L K (.inr e)) (test P n L K (.inr e)) =
      if 0 < P.exchange e then 1 - ((1 + d * P.exchange e)⁻¹)^K else 1 := by
  change (model P C hd n).coins.mean ⊥ (bundle n L K (.inr e))
    (fun ω => if 0 < P.exchange e then (if ω.Nonempty then 1 else 0) else 1) = _
  by_cases hh : 0 < P.exchange e
  · simp only [hh,ite_true,Model.some_on,bundle,prod_product,prod_singleton,hcoin,
      prod_const,window_size h]
  simp [hh,Model.mean_const]

variable [Fintype E]

def mass (d : ℝ) (K : ℕ) :=
  (∏ j, ((1 + q C * P.jump d j)⁻¹)^K) *
    ∏ e, if 0 < P.exchange e then 1 - ((1 + d * P.exchange e)⁻¹)^K else 1

theorem slab_mass (h : L + K ≤ n) :
    (model P C hd n).coins.mean ⊥ (slab n L K) (good P n L K) = mass P C d K := by
  unfold good
  rw [(model P C hd n).coins_blocks (bundle n L K) (test P n L K)
    univ (fun u _ => bundle_sub u) (fun _ _ _ _ => bundle_disjoint),Fintype.prod_sum_type]
  simp only [vprob P C hd h,hprob P C hd h,mass]

end Quench.FK.Network.Slab
end
