module

public import Quench.FK.Order

/-!
# The boundary condition left by an exterior disclosure

On the finite graph the conditional law can be read from the component
count after all open exterior edges have been identified. The formulas
are identities of finite sums and include tests which use those
identifications.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

variable {V E : Type*} [DecidableEq E] {A B : Finset E}

theorem recover_inside {ω ξ : Finset E} (hd : Disjoint A B) (hω : ω ⊆ A) (hξ : ξ ⊆ B) :
    (ω ∪ ξ) ∩ A = ω := by
  rw [union_inter_distrib_right, inter_eq_left.mpr hω,
    disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left hξ), union_empty]

theorem recover_outside {ω ξ : Finset E} (hd : Disjoint A B) (hω : ω ⊆ A) (hξ : ξ ⊆ B) :
    (ω ∪ ξ) ∩ B = ξ := by
  rw [union_comm]
  exact recover_inside hd.symm hξ hω

theorem split_edges (hd : Disjoint A B) (f : Finset E → ℝ) :
    ∑ ω ∈ (A ∪ B).powerset, f ω =
      ∑ ξ ∈ B.powerset, ∑ ω ∈ A.powerset, f (ω ∪ ξ) := by
  rw [← Finset.sum_product B.powerset A.powerset (fun p => f (p.2 ∪ p.1))]
  symm
  refine sum_nbij' (fun p => p.2 ∪ p.1) (fun ω => (ω ∩ B, ω ∩ A)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    obtain ⟨hξ, hω⟩ := mem_product.mp hp
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp hω) (mem_powerset.mp hξ))
  · intro ω _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right, mem_powerset.mpr inter_subset_right⟩
  · rintro ⟨ξ, ω⟩ hp
    obtain ⟨hξ, hω⟩ := mem_product.mp hp
    have h := mem_powerset.mp hω
    have k := mem_powerset.mp hξ
    exact Prod.ext (recover_outside hd h k) (recover_inside hd h k)
  · intro ω hω
    exact (inter_union_distrib_left _ _ _).symm.trans (inter_eq_left.mpr (mem_powerset.mp hω))

namespace Model

variable (P : Model V E) (r : Setoid V)

def record (B : Finset E) (ω : Finset E) : Setoid V := r ⊔ links P.ends (ω ∩ B)

theorem record_order {r s : Setoid V} (h : r ≤ s) (B : Finset E) {ω ξ : Finset E} (k : ω ⊆ ξ) :
    P.record r B ω ≤ P.record s B ξ :=
  sup_le_sup h (links_mono _ (inter_subset_inter k le_rfl))

theorem weight_union {ω ξ : Finset E} (h : Disjoint ω ξ) :
    P.weight r (ω ∪ ξ) = P.openProd ξ * P.weight (r ⊔ links P.ends ξ) ω := by
  unfold weight openProd
  rw [prod_union h, links_union, ← sup_assoc, sup_right_comm, mul_comm _ (∏ e ∈ ξ, _), mul_assoc]

theorem total_cut (hd : Disjoint A B) (f : Finset E → ℝ) :
    P.total r (A ∪ B) f = ∑ ξ ∈ B.powerset,
      P.openProd ξ * P.total (r ⊔ links P.ends ξ) A (fun ω => f (ω ∪ ξ)) := by
  unfold total
  rw [split_edges hd]
  refine sum_congr rfl fun ξ hξ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun ω hω => ?_
  rw [weight_union _ _ (hd.mono (mem_powerset.mp hω) (mem_powerset.mp hξ)), mul_assoc]

/-- Conditioning on the entire exterior, including zero-probability
configurations with zero weight in the outer sum. -/
theorem conditional (hd : Disjoint A B) (f : Finset E → ℝ) :
    P.mean r (A ∪ B) f =
      P.mean r (A ∪ B) (fun x => P.mean (P.record r B x) A (fun ω => f (ω ∪ x ∩ B))) := by
  unfold mean
  rw [total_cut _ _ hd, total_cut _ _ hd]
  refine congrArg (· / P.Z r (A ∪ B)) (sum_congr rfl fun ξ hξ => ?_)
  let s := r ⊔ links P.ends ξ
  let c := P.mean s A fun ω => f (ω ∪ ξ)
  refine congrArg (P.openProd ξ * ·) ?_
  calc
    _ = P.total s A (fun _ => c) := by rw [total_const]; exact (P.Z_mean s A _).symm
    _ = _ := by
      unfold total
      refine sum_congr rfl fun ω hω => ?_
      dsimp only [record]
      rw [recover_outside hd (mem_powerset.mp hω) (mem_powerset.mp hξ)]
      rfl

theorem interior (hd : Disjoint A B) (f : Setoid V → Finset E → ℝ) :
    P.mean r (A ∪ B) (fun x => f (P.record r B x) (x ∩ A)) =
      P.mean r (A ∪ B) (fun x => P.mean (P.record r B x) A (f (P.record r B x))) := by
  rw [conditional _ _ hd]
  refine P.mean_congr _ _ fun x _ => P.mean_congr _ _ fun ω hω => ?_
  rw [recover_inside hd hω inter_subset_right]
  unfold record
  rw [recover_outside hd hω inter_subset_right]

theorem prob_cut (hd : Disjoint A B) (a : V × V) :
    P.prob r (A ∪ B) a =
      P.mean r (A ∪ B) (fun x => P.prob (P.record r B x) A a) := by
  unfold prob
  rw [conditional _ _ hd]
  refine P.mean_congr _ _ fun x _ => P.mean_congr _ _ fun ω _ => ?_
  unfold connect record
  rw [links_union, ← sup_assoc, sup_right_comm]

end Model

end Quench.FK
