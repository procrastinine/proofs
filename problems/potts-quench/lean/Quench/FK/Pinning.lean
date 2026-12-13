module

public import Quench.FK.Split
public import Quench.Potts.Generator

/-!
# Conditioning an exterior set of prescribed colours

After vertices prescribed the same colour are identified, a single
marked vertex remains for each prescribed colour. The exact price of
conditioning is a uniform-colour factor times the probability that
these vertices are in different components.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

open Potts
variable {V E C I : Type*}

def Apart (x : I → V) (r : Setoid V) : Prop :=
  ∀ i j, r (x i) (x j) → i = j

def separated (x : I → V) (r : Setoid V) : ℝ := if Apart x r then 1 else 0

theorem separated_nonneg (x : I → V) (r : Setoid V) : 0 ≤ separated x r := by
  unfold separated
  split <;> simp

theorem separated_anti (x : I → V) : Antitone (separated x) := by
  intro r s h
  by_cases hs : Apart x s
  · have hr : Apart x r := fun i j hj => hs i j (h hj)
    simp [separated, hr, hs]
  · rw [show separated x s = 0 by simp [separated, hs]]
    exact separated_nonneg _ _

theorem apart_of_pins {x : I → V} {d : I → C} (hd : Function.Injective d)
    {r : Setoid V} {c : V → C} (hr : r ≤ Setoid.ker c) (hc : c ∘ x = d) : Apart x r := by
  intro i j hij
  apply hd
  rw [← hc]
  exact hr hij

variable [Fintype I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

def pins (x : I → V) (d : I → C) (c : V → C) : ℝ := δ (c ∘ x) d

omit [Fintype V] [DecidableEq V] in
theorem pins_product (x : I → V) (d : I → C) (c : V → C) :
    q C ^ Fintype.card I * pins x d c = ∏ i, q C * δ (c (x i)) (d i) := by
  rw [prod_mul_distrib, prod_const, card_univ]
  have he := prod_delta (c ∘ x) d
  rw [δ_symm d] at he
  exact congrArg (q C ^ Fintype.card I * ·) he.symm

omit [Fintype V] [DecidableEq V] in
theorem prescribed_cluster [Nonempty C] (x : I → V) (d : I → C) (r : Setoid V)
    (h : Apart x r) (k : Quotient r) :
    clusterMean r x (fun i c => q C * δ c (d i)) k = 1 := by
  have hq : q C ≠ 0 := by simp [q, Fintype.card_ne_zero]
  unfold clusterMean
  by_cases hk : ∃ i, Quotient.mk r (x i) = k
  · obtain ⟨i, rfl⟩ := hk
    have hs : univ.filter (fun j => Quotient.mk r (x j) = Quotient.mk r (x i)) = {i} := by
      ext j
      simp only [mem_filter, mem_univ, true_and, Quotient.eq, mem_singleton]
      exact ⟨h j i, fun hj => hj ▸ r.refl' _⟩
    simp [hs, δ, mul_ite, hq]
  · push Not at hk
    simp [hk, q, Fintype.card_ne_zero]

theorem pins_conditional [Nonempty C] (x : I → V) {d : I → C} (hd : Function.Injective d)
    (r : Setoid V) :
    q C ^ Fintype.card I * colourMean r (pins x d) = separated x r := by
  by_cases h : Apart x r
  · rw [separated, ite_eq_left h]
    have he : q C ^ Fintype.card I * colourMean r (pins x d) =
        colourMean r (fun c => ∏ i, q C * δ (c (x i)) (d i)) := by
      simp only [← pins_product, colourMean, colour_sum_mul, mul_div_assoc]
    rw [he, cluster_product r x (fun i c => q C * δ c (d i))]
    exact prod_eq_one fun k _ => prescribed_cluster x d r h k
  · have hz : colourSum r (pins x d) = 0 := by
      refine sum_eq_zero fun c _ => ?_
      split
      · rename_i hc
        exact ite_eq_right (fun he => h (apart_of_pins hd hc he))
      · rfl
    simp [colourMean, hz, separated, h]

namespace Model

variable (P : Model V E) (r : Setoid V) (T : Finset E)

theorem pins_partition [Nonempty C] (hq : P.q = Potts.q C)
    (x : I → V) {d : I → C} (hd : Function.Injective d) :
    Potts.q C ^ Fintype.card I * P.spinTotal r T (pins x d) =
      P.total r T (fun ω => separated x (r ⊔ links P.ends ω)) := by
  rw [spin_numerator _ _ _ hq, ← total_mul]
  exact congrArg (P.total r T) (funext fun _ => pins_conditional _ hd _)

theorem pins_zero (x : I → V) {d : I → C} (hd : Function.Injective d)
    (h : ¬Apart x r) (f : (V → C) → ℝ) :
    P.spinTotal r T (fun c => pins x d c * f c) = 0 := by
  unfold spinTotal colourSum
  refine sum_eq_zero fun c _ => ?_
  split
  · rename_i hc
    have he : c ∘ x ≠ d := fun he => h (apart_of_pins hd hc he)
    simp [pins, δ, he]
  · rfl

end Model

end Quench.FK
