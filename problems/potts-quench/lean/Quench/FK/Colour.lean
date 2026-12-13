module

public import Quench.FK.Model
public import Quench.Potts.Exchange

/-!
# Colour sums on a connected-component partition

Compatible colourings of the vertices correspond to unrestricted
colourings of the quotient. In a product of marked spins each component
therefore contributes its own one-colour average.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

open Potts
variable {V C I : Type*} [Fintype V] [DecidableEq V] [Fintype C]

def colourSum (r : Setoid V) (f : (V → C) → ℝ) : ℝ :=
  ∑ c, if r ≤ Setoid.ker c then f c else 0

def colourMean (r : Setoid V) (f : (V → C) → ℝ) : ℝ :=
  colourSum r f / q C ^ components r

theorem colour_quotient (r : Setoid V) (f : (V → C) → ℝ) :
    colourSum r f = ∑ c : Quotient r → C, f (c ∘ Quotient.mk r) := by
  unfold colourSum
  rw [← sum_filter, sum_subtype _ (p := fun c : V → C => r ≤ Setoid.ker c)
    (fun _ => by simp) f]
  exact Fintype.sum_equiv (Setoid.liftEquiv r) _ _ (fun _ => rfl)

theorem colour_count (r : Setoid V) (C : Type*) [Fintype C] :
    colourSum r (fun _ : V → C => 1) = q C ^ components r := by
  rw [colour_quotient]
  simp [components, Nat.card_eq_fintype_card, q]

theorem colour_sum_mul (r : Setoid V) (x : ℝ) (f : (V → C) → ℝ) :
    colourSum r (fun c => x * f c) = x * colourSum r f := by
  rw [colour_quotient, colour_quotient, mul_sum]

theorem colour_sum_sub (r : Setoid V) (f g : (V → C) → ℝ) :
    colourSum r (fun c => f c - g c) = colourSum r f - colourSum r g := by
  rw [colour_quotient, colour_quotient, colour_quotient, sum_sub_distrib]

theorem colour_sum_const (r : Setoid V) (x : ℝ) (C : Type*) [Fintype C] :
    colourSum r (fun _ : V → C => x) = q C ^ components r * x := by
  rw [← colour_count]
  simp only [colour_quotient, sum_mul, one_mul]

theorem colour_sum_le (r : Setoid V) {f : (V → C) → ℝ} {M : ℝ}
    (h : ∀ c, |f c| ≤ M) : |colourSum r f| ≤ q C ^ components r * M := by
  rw [← colour_sum_const, colour_quotient, colour_quotient]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => h _)

theorem colour_eq_bot (f : (V → C) → ℝ) :
    colourSum ⊥ f = ∑ c, f c := by simp [colourSum]

theorem colour_append (r s : Setoid V) (f : (V → C) → ℝ) :
    colourSum (r ⊔ s) f = colourSum r (fun c => if s ≤ Setoid.ker c then f c else 0) := by
  simp only [colourSum, sup_le_iff, ite_and]

theorem colour_mean_eq [Nonempty C] (r : Setoid V) (f : (V → C) → ℝ) :
    q C ^ components r * colourMean r f = colourSum r f :=
  mul_div_cancel₀ _ (pow_ne_zero _ (by simp [q, Fintype.card_ne_zero]))

variable [Fintype I]

/-- Average of the product over one cluster. The product for an
unmarked cluster is empty. -/
def clusterMean (r : Setoid V) (x : I → V) (f : I → C → ℝ) (k : Quotient r) : ℝ :=
  (∑ c : C, ∏ i with Quotient.mk r (x i) = k, f i c) / q C

theorem cluster_product (r : Setoid V) (x : I → V) (f : I → C → ℝ) :
    colourMean r (fun c => ∏ i, f i (c (x i))) =
      ∏ k : Quotient r, clusterMean r x f k := by
  unfold colourMean clusterMean
  rw [colour_quotient, prod_div_distrib, prod_const, card_univ,
    show components r = Fintype.card (Quotient r) from Nat.card_eq_fintype_card,
    Fintype.prod_sum]
  refine congrArg (· / q C ^ Fintype.card (Quotient r)) (sum_congr rfl fun c _ => ?_)
  rw [← prod_fiberwise univ (fun i => Quotient.mk r (x i)) (fun i => f i ((c ∘ _) (x i)))]
  refine prod_congr rfl fun k _ => prod_congr rfl fun i hi => ?_
  rw [Function.comp_apply, (mem_filter.mp hi).2]

/-- A centred mark gives zero when no other marked point shares its
cluster. -/
theorem isolated_colour (r : Setoid V) (x : I → V) (f : I → C → ℝ) (j : I)
    (hj : ∑ c, f j c = 0) (h : ∀ i, r (x i) (x j) → i = j) :
    colourMean r (fun c => ∏ i, f i (c (x i))) = 0 := by
  rw [cluster_product]
  refine prod_eq_zero (mem_univ (Quotient.mk r (x j))) ?_
  have he : univ.filter (fun i => Quotient.mk r (x i) = Quotient.mk r (x j)) = {j} := by
    ext i
    simp only [mem_filter, mem_univ, true_and, Quotient.eq, mem_singleton]
    exact ⟨h i, fun hij => hij ▸ r.refl' _⟩
  simp [clusterMean, he, hj]

theorem one_colour [Nonempty C] (r : Setoid V) (x : V) (f : C → ℝ) :
    colourMean r (fun c => f (c x)) = (∑ c, f c) / q C := by
  have he := cluster_product r (fun _ : Unit => x) (fun _ => f)
  simp only [Fintype.prod_unique] at he
  rw [he, Fintype.prod_eq_single (Quotient.mk r x)]
  · simp [clusterMean]
  · intro k hk
    have hn : Quotient.mk r x ≠ k := Ne.symm hk
    simp [clusterMean, hn, q, Fintype.card_ne_zero]

theorem colour_pair [Nonempty C] (r : Setoid V) (x y : V) (f g : C → ℝ)
    (hf : ∑ c, f c = 0) :
    colourMean r (fun c => f (c x) * g (c y)) =
      ((∑ c, f c * g c) / q C) * linked r (x,y) := by
  by_cases h : r x y
  · rw [show linked r (x,y) = 1 by simp [linked, h], mul_one,
      ← one_colour r x (fun c => f c * g c)]
    unfold colourMean
    rw [colour_quotient, colour_quotient]
    simp only [Function.comp_apply, Quotient.eq.mpr h]
  · have hi : ∀ i : Bool, r (if i then y else x) x → i = false := by
      rintro (_ | _) <;> simp [mt r.symm' h]
    have he := isolated_colour r (fun i : Bool => if i then y else x)
      (fun i => if i then g else f) false hf hi
    simpa [Fintype.prod_bool, mul_comm, linked, h] using he

end Quench.FK
