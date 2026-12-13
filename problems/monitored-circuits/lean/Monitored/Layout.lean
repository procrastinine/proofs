module

public import Monitored.ExchangeForm

/-!
# Labelling the pairs in a configuration of bits
-/

@[expose] public section
noncomputable section

open Finset Matrix
open scoped Kronecker

namespace Monitored.Exclusion

abbrev Bits (I : Type*) := I → Bool

abbrev Layout (α I : Type*) := α × Bool ≃ I

variable {α I : Type*} (σ : Layout α I)

def pack : Bits I ≃ States α :=
  (((Equiv.arrowCongr σ.symm (Equiv.refl Bool)).trans
    (Equiv.curry α Bool Bool)).trans (Equiv.piCongrRight fun _ => Equiv.boolArrowEquivProd Bool))

theorem pack_val (x : Bits I) (i : α) :
    pack σ x i = (x (σ (i,false)), x (σ (i,true))) := rfl

def start (i : α) := σ (i,false)

def finish (i : α) := σ (i,true)

def exchange (i j : I) (x : Bits I) : Bits I := by
  classical exact x ∘ Equiv.swap i j


theorem pack_flip [DecidableEq α] (x : Bits I) (i : α) :
    pack σ (exchange (start σ i) (finish σ i) x) = flip {i} (pack σ x) := by
  funext j
  rw [pack_val,flip,pack_val]
  by_cases hj : j = i
  · subst j
    simp [exchange,start,finish]
  · simp [exchange,start,finish,hj,Equiv.swap_apply_of_ne_of_ne]

variable [Fintype I] [DecidableEq I] [Fintype α] [DecidableEq α]

def pairing (f g : Bits I → ℝ) := (∑ x, f x * g x) / 2^Fintype.card I

def fourier (f : Bits I → ℝ) (a : Bits I) :=
  ∑ x, f x * ∏ i, (spin (a i) (x i) / 2)

theorem packing_inner (f g : Bits I → ℝ) :
    pairing f g = inner (f ∘ (pack σ).symm) (g ∘ (pack σ).symm) := by
  rw [pairing,inner,← (pack σ).sum_comp,← Fintype.card_congr σ]
  simp only [Function.comp_apply,Equiv.symm_apply_apply,Fintype.card_prod,Fintype.card_bool]
  rw [Nat.mul_comm,pow_mul]
  norm_num

theorem packing_fourier (f : Bits I → ℝ) (a : Bits I) :
    fourier f a = coeff walsh (f ∘ (pack σ).symm) (pack σ a) := by
  rw [fourier,coeff,← (pack σ).sum_comp]
  refine sum_congr rfl fun x _ => ?_
  rw [Function.comp_apply,Equiv.symm_apply_apply,← σ.prod_comp,Fintype.prod_prod_type]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  simp only [Fintype.prod_bool,walsh,pack_val]
  ring

def price (g : Bits I → ℝ) (i j : I) := pairing g g - pairing g (g ∘ exchange i j)

theorem packing_price (g : Bits I → ℝ) (i : α) :
    price g (start σ i) (finish σ i) = loss i (g ∘ (pack σ).symm) := by
  have he : (g ∘ exchange (start σ i) (finish σ i)) ∘ (pack σ).symm =
      (g ∘ (pack σ).symm) ∘ flip {i} := by
    funext x
    obtain ⟨y,rfl⟩ := (pack σ).surjective x
    simp only [Function.comp_apply,Equiv.symm_apply_apply,← pack_flip]
  rw [price,packing_inner σ,packing_inner σ,he,loss]

theorem price_sq (g : Bits I → ℝ) (i j : I) :
    price g i j = ((∑ x, (g x - g (exchange i j x)) ^ 2) / 2^Fintype.card I) / 2 := by
  have he : (∑ x, g (exchange i j x) ^ 2) = ∑ x, g x ^ 2 := by
    have h : Function.Involutive (exchange i j) := by
      intro x
      ext l
      simp [exchange]
    exact Fintype.sum_bijective _ h.bijective _ (fun x => g x ^ 2) fun _ => rfl
  simp only [price,pairing,Function.comp_apply,sub_sq,sum_add_distrib,sum_sub_distrib,
    he,← sq, mul_assoc,← mul_sum]
  ring

theorem price_nonneg (g : Bits I → ℝ) (i j : I) : 0 ≤ price g i j := by
  rw [price_sq]
  positivity

end Monitored.Exclusion
