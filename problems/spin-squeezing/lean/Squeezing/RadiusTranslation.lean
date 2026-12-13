module

public import Squeezing.RadiusExchange
public import Squeezing.DiffuseSchur

@[expose] public section

/-!
# Comparing exchange across short and long displacements
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

open DiffuseSpin (len len_sq len_add len_scale len_pos len_upper)

variable {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
variable (e : Fin N ≃ Γ) (v : Space N)

def stepCost (x : Γ) : ℝ :=
  len (fun i : Γ => separation v (e.symm i) (e.symm (i+x)))

theorem stepCost_nn (x : Γ) : 0 ≤ stepCost e v x := len_pos _

theorem stepCost_sq (x : Γ) :
    stepCost e v x ^ 2 = ∑ i : Γ, separation v (e.symm i) (e.symm (i+x)) ^ 2 :=
  len_sq _

theorem stepCost_shift (x y : Γ) :
    len (fun i : Γ => separation v (e.symm (i+x)) (e.symm (i+x+y))) = stepCost e v y := by
  apply (sq_eq_sq₀ (len_pos _) (stepCost_nn _ _ _)).mp
  rw [len_sq,stepCost_sq]
  exact Fintype.sum_equiv (Equiv.addRight x) _ _ (fun _ => rfl)

theorem stepCost_path (x y : Γ) :
    stepCost e v (x+y) ≤ 2*stepCost e v x + stepCost e v y := by
  unfold stepCost
  refine (len_upper (g:=fun i => 2*separation v (e.symm i) (e.symm (i+x)) +
    separation v (e.symm (i+x)) (e.symm (i+x+y))) (fun _ => separation_nn _ _ _) fun i => ?_).trans ?_
  · rw [←add_assoc]
    exact separation_path v _ (e.symm (i+x)) _
  refine (len_add _ _).trans ?_
  rw [len_scale,abs_of_pos (by norm_num : (0:ℝ) < 2),stepCost_shift]
  exact le_rfl

theorem deficit_steps (hn : 0 < N) :
    expval (deficit N) v = (N:ℝ)⁻¹ * ∑ x, stepCost e v x^2 := by
  rw [←uniform_cost hn,singletCost]
  simp only [uniform_apply,stepCost_sq,←Finset.mul_sum]
  rw [Finset.sum_comm (f:=fun x i => separation v (e.symm i) (e.symm (i+x)) ^ 2)]
  apply congrArg ((N:ℝ)⁻¹ * ·)
  refine Fintype.sum_equiv e _ _ fun i => ?_
  rw [e.symm_apply_apply]
  refine Fintype.sum_equiv (e.trans (Equiv.subRight (e i))) _ _ fun j => ?_
  simp

theorem exchange_row (C : Finset Γ) [DecidableEq Γ] (k : Fin N) :
    (∑ i, ∑ j, block e C k i * block e C k j * separation v i j^2) =
      ∑ x, ∑ y, uniformWeight C x * uniformWeight C y *
        separation v (e.symm (e k-x)) (e.symm (e k-y))^2 := by
  refine Fintype.sum_equiv (e.trans (Equiv.subLeft (e k))) _ _ fun i => ?_
  refine Fintype.sum_equiv (e.trans (Equiv.subLeft (e k))) _ _ fun j => ?_
  simp [block]

theorem exchange_steps (C : Finset Γ) [DecidableEq Γ] :
    singletCost (profile (block e C) 1) v =
      ∑ x, ∑ y, uniformWeight C x * uniformWeight C y * stepCost e v (x-y)^2 := by
  simp only [singletCost,overlap_entry,Finset.sum_mul]
  conv_lhs =>
    enter [2,i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [exchange_row]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_sum,stepCost_sq]
  refine congrArg (_ * ·) (Fintype.sum_equiv (e.trans (Equiv.subRight x)) _ _ fun i => ?_)
  simp only [Equiv.trans_apply,Equiv.subRight_apply,sub_add_sub_cancel]

theorem block_steps (C : Finset Γ) [DecidableEq Γ] :
    ∑ x ∈ C, ∑ y ∈ C, stepCost e v (x-y)^2 =
      (C.card:ℝ)^2 * singletCost (profile (block e C) 1) v := by
  by_cases h : C.Nonempty
  · have hp : 0 < (C.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr h
    rw [exchange_steps]
    have hs : (∑ x, ∑ y, uniformWeight C x * uniformWeight C y * stepCost e v (x-y)^2) =
        ((C.card:ℝ)^2)⁻¹ * (∑ x ∈ C, ∑ y ∈ C, stepCost e v (x-y)^2) := by
      rw [←Finset.sum_subset (Finset.subset_univ C) (fun i _ hi => by simp [uniformWeight,hi]),
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      rw [←Finset.sum_subset (Finset.subset_univ C) (fun i _ hi => by simp [uniformWeight,hi]),
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun y hy => by simp [uniformWeight,hx,hy,sq]
    rw [hs,mul_inv_cancel_left₀ (by positivity)]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

end Squeezing.Radius
