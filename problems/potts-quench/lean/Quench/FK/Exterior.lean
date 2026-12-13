module

public import Quench.FK.Invariant
public import Quench.FK.Cut

/-!
# Exterior conditioning for local invariant observables

Suppose the insertion is small for the uncoloured problem with each
wiring of the marked exterior classes. On an exterior record which
already joins two marked classes, the prescribed spin numerator
vanishes. On the remaining records, inclusion and exclusion costs a
factor depending only on the number of colours.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

open Potts
variable {V E C I : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

def expansionCost (I : Type*) [Fintype I] : ℝ := (offDiag I).powerset.card

theorem expansionCost_nonneg (I : Type*) [Fintype I] : 0 ≤ expansionCost I :=
  Nat.cast_nonneg _

omit [DecidableEq C] in
theorem expansionCost_le [Fintype I] {d : I → C} (hd : Function.Injective d) :
    expansionCost I ≤ 2 ^ (Fintype.card C * Fintype.card C) := by
  have h := Fintype.card_le_of_injective _ hd
  have hc : (offDiag I).card ≤ Fintype.card C * Fintype.card C :=
    (card_le_univ _).trans (by rw [Fintype.card_prod]; exact Nat.mul_le_mul h h)
  unfold expansionCost
  rw [card_powerset, Nat.cast_pow]
  norm_num
  exact pow_le_pow_right₀ (by norm_num) hc

namespace Model

variable (P : Model V E) (r s : Setoid V) (T : Finset E)

omit [DecidableEq V] in
theorem Z_order {r s : Setoid V} (h : r ≤ s) : P.Z s T ≤ P.Z r T := by
  rw [Z_sum, Z_sum]
  exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ P.one_le (components_antitone (sup_le_sup_right h _)))
    (prod_nonneg fun e _ => P.nonneg e)

variable {A B : Finset E} [DecidableEq E]

/-- Revealing edges only in the exterior, keeping the spin sum inside. -/
theorem spin_cut (hd : Disjoint A B) (f : (V → C) → ℝ) :
    P.spinTotal r (A ∪ B) f = ∑ ξ ∈ B.powerset,
      P.openProd ξ * P.spinTotal (r ⊔ links P.ends ξ) A f := by
  rw [spin_total, split_edges hd]
  refine sum_congr rfl fun ξ hξ => ?_
  rw [spin_total, mul_sum]
  refine sum_congr rfl fun ω hω => ?_
  dsimp only [openProd]
  rw [prod_union (hd.mono (mem_powerset.mp hω) (mem_powerset.mp hξ)),
    links_union, ← sup_assoc, sup_right_comm, mul_comm _ (∏ e ∈ ξ, _), mul_assoc]

omit [Fintype V] [DecidableEq V] in
theorem exterior_total (hd : Disjoint A B) (g : Finset E → ℝ) :
    P.total r (A ∪ B) (fun ω => g (ω ∩ B)) =
      ∑ ξ ∈ B.powerset, P.openProd ξ * (P.Z (r ⊔ links P.ends ξ) A * g ξ) := by
  rw [total_cut _ _ hd]
  refine sum_congr rfl fun ξ hξ => congrArg (P.openProd ξ * ·) ?_
  rw [← total_const]
  refine sum_congr rfl fun ω hω => ?_
  dsimp only
  rw [recover_outside hd (mem_powerset.mp hω) (mem_powerset.mp hξ)]

variable [Fintype I]

omit [DecidableEq E] in
theorem uncoloured_sum (hq : P.q = Potts.q C) (x : I → V)
    {d : I → C} (hd : Function.Injective d) {f : (V → C) → ℝ} (hf : Invariant f)
    {L : ℝ} (hL : 0 ≤ L)
    (hu : ∀ D ∈ (offDiag I).powerset,
      |P.insertion (r ⊔ links (Prod.map x x) D) s T f| ≤ L) :
    |P.spinTotal r T (fun c => pins x d c * f c)| ≤
      expansionCost I * L * (P.Z (r ⊔ s) T * separated x r) := by
  by_cases hr : Apart x r
  · rw [separated, ite_eq_left hr, mul_one]
    have hn : (1 : ℝ) ≤ ((univ.filter (fun z : I → C => Function.Injective z)).card : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr ⟨d, mem_filter.mpr ⟨mem_univ d, hd⟩⟩ :
        0 < (univ.filter (fun z : I → C => Function.Injective z)).card)
    refine (le_mul_of_one_le_left (abs_nonneg _) hn).trans ?_
    rw [← abs_of_nonneg (zero_le_one.trans hn), ← abs_mul, pin_expansion _ _ _ x hd hf]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hb (D : Finset (I × I)) (hD : D ∈ (offDiag I).powerset) :
        |(-1 : ℝ) ^ D.card * P.spinTotal (r ⊔ links (Prod.map x x) D) T f| ≤
          L * P.Z (r ⊔ s) T := by
      have k := hu D hD
      rw [insertion, spin_partition _ _ _ hq, abs_div, abs_of_pos (P.Z_pos _ _),
        div_le_iff₀ (P.Z_pos _ _)] at k
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact k.trans (mul_le_mul_of_nonneg_left
        (P.Z_order T (sup_le_sup_right le_sup_left s)) hL)
    refine (sum_le_sum hb).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, ← mul_assoc]
    rfl
  · rw [P.pins_zero r T x hd hr f]
    simp [separated, hr]

theorem prescribed_sum (hAB : Disjoint A B) (hq : P.q = Potts.q C)
    (x : I → V) {d : I → C} (hd : Function.Injective d)
    {f : (V → C) → ℝ} (hf : Invariant f) {L : ℝ} (hL : 0 ≤ L)
    (hu : ∀ ξ ⊆ B, ∀ D ∈ (offDiag I).powerset,
      |P.insertion (r ⊔ links P.ends ξ ⊔ links (Prod.map x x) D) s A f| ≤ L) :
    |P.spinTotal r (A ∪ B) (fun c => pins x d c * f c)| ≤
      expansionCost I * L * P.total (r ⊔ s) (A ∪ B) (fun ω => separated x (P.record r B ω)) := by
  rw [spin_cut _ _ hAB]
  unfold record
  rw [exterior_total _ _ hAB (fun ξ => separated x (r ⊔ links P.ends ξ)), mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ξ hξ => ?_)
  have hp : 0 ≤ P.openProd ξ := prod_nonneg fun e _ => P.nonneg e
  rw [abs_mul, abs_of_nonneg hp, sup_right_comm r s, mul_left_comm (expansionCost I * L)]
  exact mul_le_mul_of_nonneg_left
    (P.uncoloured_sum _ s A hq x hd hf hL (hu ξ (mem_powerset.mp hξ))) hp

end Model

end Quench.FK
