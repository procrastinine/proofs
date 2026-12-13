module

public import Quench.Network.Mesh

/-!
# Two observables on free ends of an open strip
-/

@[expose] public section
noncomputable section

open Finset

namespace Quench.FK.Network.Slab

open scoped Classical
open Potts Matrix Filter Topology

variable {J E C : Type*} {n L K m r : ℕ} {d : ℝ}

theorem open_form {X : Type*} [Fintype X] [DecidableEq X] (A : Matrix X X ℝ)
    (f g : X → ℝ) :
    f ⬝ᵥ (A^(n+1) *ᵥ g) =
      ∑ x : Fin (n+2) → X, Strip.weight (fun _ => A) x * (f (x 0) * g (x (Fin.last (n+1)))) := by
  rw [← Equiv.sum_comp (Strip.pack n X),Fintype.sum_prod_type,← ringProduct_const]
  unfold mulVec dotProduct
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [ringProduct_apply,sum_mul,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [Strip.weight,Strip.first,Strip.last,Strip.before,Strip.after]
  ring

variable (P : Network J E) [Fintype J] [Fintype E] [Fintype C] [DecidableEq C]
    (hd : 0 < d)

def scale (d : ℝ) (n : ℕ) := (∏ j, P.jump d j)^n

include hd

theorem layer (c : Site n J → C) (i : Fin n) :
    P.kernel C d (rows n J C c i.castSucc) (rows n J C c i.succ) =
      (∏ j, P.jump d j) * ∏ b, (1 + odds P C d (i,b) *
        δ (c (ends P (i,b)).1) (c (ends P (i,b)).2)) := by
  rw [Fintype.prod_sum_type, ← mul_assoc, ← prod_mul_distrib]
  unfold kernel
  refine congrArg₂ (· * ·) (prod_congr rfl fun j _ => ?_) (prod_congr rfl fun e _ => ?_)
  · dsimp only [odds, ends]
    rw [mul_add, mul_one, ← mul_assoc,
      mul_inv_cancel₀ (P.jump_pos hd j).ne', one_mul, add_comm]
    rfl
  · simp only [odds, ends, mul_assoc]
    rfl

variable [Nonempty C] [DecidableEq J]

omit [DecidableEq J] in
theorem weights (c : Site (n+1) J → C) :
    Strip.weight (fun _ => P.kernel C d) (rows (n+1) J C c) =
      scale P d (n+1) * (model P C hd (n+1)).spinWeight univ c := by
  simp only [Strip.weight,layer P hd,scale,Model.spinWeight,Fintype.prod_prod_type,
    prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  rfl

theorem transfer (hn : 0 < n) (f g : (J → C) → ℝ) :
    f ⬝ᵥ (P.kernel C d ^ n *ᵥ g) =
      scale P d n * (model P C hd n).spinTotal ⊥ univ
        (fun c => f (c ∘ left n) * g (c ∘ right n)) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [open_form,Model.spinTotal,colour_eq_bot,mul_sum,
      ← Equiv.sum_comp (rows (n+1) J C).symm]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_assoc (scale _ _ _),← weights P hd,Equiv.apply_symm_apply]
    rfl

theorem pos (C : Type*) [Fintype C] [Nonempty C] [DecidableEq C] (hn : 0 < n) :
    0 < (1 : (J → C) → ℝ) ⬝ᵥ (P.kernel C d ^ n *ᵥ 1) := by
  rw [transfer P hd hn]
  refine mul_pos (pow_pos (prod_pos fun j _ => P.jump_pos hd j) _ ) ?_
  rw [Model.spinTotal,colour_eq_bot]
  simpa only [Pi.one_apply,mul_one] using
    sum_pos (s := univ) (fun c _ => (model P C hd n).spinWeight_pos univ c)
      (univ_nonempty (α := Site n J → C))

end Quench.FK.Network.Slab
end
