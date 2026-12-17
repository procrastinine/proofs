import Kpz.ThermalState.FusionMurphy

/-!
# Commuting contents with an auxiliary representation

In a tensor product with an extra representation, the increment of
the quadratic Casimir is the usual Jucys--Murphy element plus the
coupling to the extra factor. Only the exchange relations are needed
to prove that these increments commute.
-/

noncomputable section

open Equiv Finset
namespace Kpz.ThermalState.Fusion

variable {n : ℕ} {R : Type*} [Ring R]

/-- The relations of a collection of permuted couplings to one common
factor. The second identity is the matrix-unit commutation relation. -/
structure Couplings (S : Perm (Fin n) →* R) (X : Fin n → R) : Prop where
  permute : ∀ σ p, S σ * X p = X (σ p) * S σ
  bracket : ∀ p q, p ≠ q → X p * X q - X q * X p = (X q - X p) * S (swap p q)

def jucys (S : Perm (Fin n) →* R) (q : Fin n) := ∑ p ∈ Iio q, S (swap p q)

def increment (S : Perm (Fin n) →* R) (X : Fin n → R) (p : Fin n) := X p + jucys S p

namespace Couplings

variable {S : Perm (Fin n) →* R} {X : Fin n → R}
    (h : Couplings S X) {p q r : Fin n}

lemma reindex (S : Perm (Fin n) →* R) (σ : Perm (Fin n))
    (hσ : ∀ j, j < p ↔ σ j < q) (r : Fin n) :
    S σ * ∑ j ∈ Iio p, S (swap j r) =
      (∑ j ∈ Iio q, S (swap j (σ r))) * S σ := by
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_equiv σ (fun j => by simp only [mem_Iio,hσ]) ?_
  intro j _
  rw [← map_mul,← map_mul]
  apply congrArg S
  ext a
  simp only [Perm.mul_apply,swap_apply_def,σ.injective.eq_iff,apply_ite σ]

lemma jucys_commute (S : Perm (Fin n) →* R) (hp : p < r) (hq : q < r) :
    Commute (S (swap p q)) (jucys S r) := by
  have ha : ∀ j, j < r ↔ swap p q j < r := by
    intro j
    rw [swap_apply_def]
    split_ifs <;> subst_vars <;> simp_all
  have he := reindex S _ ha r
  rw [swap_apply_of_ne_of_ne hp.ne' hq.ne'] at he
  exact he

include h

lemma early_swap (hp : p < r) (hq : q < r) :
    Commute (S (swap p q)) (increment S X r) := by
  refine Commute.add_right ?_ (jucys_commute S hp hq)
  exact (h.permute (swap p q) r).trans (by rw [swap_apply_of_ne_of_ne hp.ne' hq.ne'])

lemma early_coupling (hp : p < q) : Commute (X p) (increment S X q) := by
  have h₀ : jucys S q = S (swap p q) + ∑ j ∈ (Iio q).erase p, S (swap j q) :=
    (add_sum_erase _ (fun j => S (swap j q)) (mem_Iio.mpr hp)).symm
  rw [increment,h₀,← add_assoc]
  refine Commute.add_right ?_ (Commute.sum_right _ _ _ ?_)
  · change X p * _ = _ * X p
    rw [mul_add,add_mul,h.permute,swap_apply_left]
    have e := h.bracket p q hp.ne
    rw [sub_mul] at e
    exact (sub_eq_sub_iff_add_eq_add.mp e).trans (by rw [add_comm])
  · intro j hj
    refine Commute.symm ?_
    exact (h.permute (swap j q) p).trans
      (by rw [swap_apply_of_ne_of_ne (mem_erase.mp hj).1.symm hp.ne])

theorem commuting (hp : p < q) : Commute (increment S X p) (increment S X q) :=
  (h.early_coupling hp).add_left
    (Commute.sum_left _ _ _ fun _ hj => h.early_swap ((mem_Iio.mp hj).trans hp) hp)

end Couplings
end Kpz.ThermalState.Fusion
