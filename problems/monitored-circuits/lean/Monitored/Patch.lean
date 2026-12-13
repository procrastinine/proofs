module

public import Monitored.PairProduct

/-!
# Splitting a matching into one exchange, a patch and its exterior
-/

@[expose] public section
noncomputable section

open Finset Matrix
open scoped Kronecker

namespace Monitored.Exclusion

abbrev Chart (α : Type*) (u v : ℕ) := (Unit ⊕ (Fin u ⊕ Fin v)) ≃ α

variable {α : Type*} {u v : ℕ}

def cut (σ : Chart α u v) : (Pair × (States (Fin u) × States (Fin v))) ≃ States α :=
  ((Equiv.prodCongr (Equiv.funUnique Unit Pair).symm
    (Equiv.sumArrowEquivProdArrow (Fin u) (Fin v) Pair).symm).trans
    (Equiv.sumArrowEquivProdArrow Unit (Fin u ⊕ Fin v) Pair).symm).trans
    (Equiv.arrowCongr σ (Equiv.refl Pair))

def HasPatch (f : States α → ℝ) (i : α) (m : ℕ) :=
  ∃ u v : ℕ, u ≤ m ∧ ∃ σ : Chart α u v, σ (.inl ()) = i ∧ LocalTest (f ∘ cut σ)

def nearPart (σ : Chart α u v) (M : α → Table Pair) (j : Fin u) := M (σ (.inr (.inl j)))

def farPart (σ : Chart α u v) (M : α → Table Pair) (j : Fin v) := M (σ (.inr (.inr j)))

variable [Fintype α]

theorem product_cut (σ : Chart α u v) (M : α → Table Pair)
    (x y : Pair × (States (Fin u) × States (Fin v))) :
    productLaw M (cut σ x) (cut σ y) =
    (M (σ (.inl ())) ⊗ₖ (productLaw (nearPart σ M) ⊗ₖ productLaw (farPart σ M))) x y := by
  rcases x with ⟨a,l,r⟩
  rcases y with ⟨b,k,s⟩
  unfold productLaw over
  rw [of_apply, ← σ.prod_comp]
  simp only [Fintype.prod_sum_type,Fintype.prod_unique,kronecker_apply,of_apply,
    cut,Equiv.trans_apply,Equiv.arrowCongr_apply,Equiv.symm_apply_apply,Equiv.refl_apply,
    Function.comp_apply, Prod.map_apply, Equiv.prodCongr_apply,Equiv.sumArrowEquivProdArrow_symm_apply_inl,
    Equiv.sumArrowEquivProdArrow_symm_apply_inr]
  rfl

theorem score_cut [DecidableEq α] (σ : Chart α u v) (M : α → Table Pair) (f : States α → ℝ) :
    score (productLaw M) f =
    score (M (σ (.inl ())) ⊗ₖ (productLaw (nearPart σ M) ⊗ₖ productLaw (farPart σ M)))
      (f ∘ cut σ) := by
  unfold score bil
  rw [← (cut σ).sum_comp]
  refine sum_congr rfl fun x _ => ?_
  rw [← (cut σ).sum_comp]
  exact sum_congr rfl fun y _ => by rw [product_cut]; rfl

def slow (m : ℕ) := (1/32:ℝ)^m / 2

theorem slow_pos (m : ℕ) : 0 < slow m := by unfold slow; positivity

theorem slow_le (m : ℕ) : slow m ≤ 1 := by
  have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/32) (by norm_num) (Nat.zero_le m)
  rw [pow_zero] at h
  unfold slow
  linarith

theorem slow_bound {m : ℕ} (hu : u ≤ m) :
    2 * slow m * Fintype.card (States (Fin u)) ≤ (1/8:ℝ)^Fintype.card (Fin u) := by
  have hh : (1 / 32 : ℝ) ^ m ≤ (1/32 : ℝ) ^ u :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hu
  have he : (Fintype.card (States (Fin u)) : ℝ) = 4^u := by
    simp [States, Pair]
  rw [he,Fintype.card_fin]
  calc
    _ = (1/32:ℝ)^m * 4^u := by unfold slow; ring
    _ ≤ (1/32:ℝ)^u * 4^u := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by rw [← mul_pow]; norm_num

variable [DecidableEq α] {m : ℕ} {i : α} {p : ℝ} {f : States α → ℝ}

theorem HasPatch.step (h : HasPatch f i m) (hf : YesNo f) (hp : 0 ≤ p)
    (M N : α → Table Pair) (hm : M i = swap p) (hn : N i = refresh (slow m * p))
    (hs : ∀ j, Safe (M j)) (he : ∀ j, j ≠ i → M j = N j) :
    score (productLaw M) f ≤ score (productLaw N) f := by
  obtain ⟨u,v,hu,σ,rfl,hc⟩ := h
  have hn₁ : nearPart σ M = nearPart σ N := by
    funext j
    apply he
    simp
  have hn₂ : farPart σ M = farPart σ N := by
    funext j
    apply he
    simp
  rw [score_cut σ M,score_cut σ N,hm,hn,← hn₁,← hn₂]
  exact hc.replace (fun x => hf (cut σ x))
    (product_joint (M := nearPart σ M) fun _ => (hs _).1)
    (product_joint (M := farPart σ M) fun _ => (hs _).1)
    (product_floor (M := nearPart σ M) fun _ => hs _) (by positivity) (slow_bound hu) hp

end Monitored.Exclusion
