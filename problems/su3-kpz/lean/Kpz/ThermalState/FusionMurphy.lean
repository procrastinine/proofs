import Kpz.ThermalState.FusionSorted

/-!
# Exchange symmetry inside each row of a Young path
-/

noncomputable section

open Kpz.Lax Matrix
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


open Equiv Finset
open scoped ComplexOrder

variable {ψ : Cfg d n → ℂ}

def swapAction (p q : Fin n) (ψ : Cfg d n → ℂ) (w : Cfg d n) :=
  ψ (w ∘ Equiv.swap p q)

lemma swap_twice (p q : Fin n) (ψ : Cfg d n → ℂ) :
    swapAction p q (swapAction p q ψ) = ψ := by
  funext w
  refine congrArg ψ ?_
  funext i
  simp only [Function.comp_apply,Equiv.swap_apply_self]

lemma swap_transfer (p q : Fin n) (ψ χ : Cfg d n → ℂ) :
    star ψ ⬝ᵥ swapAction p q χ = star (swapAction p q ψ) ⬝ᵥ χ := by
  let e : Equiv.Perm (Cfg d n) :=
    ⟨fun w => w ∘ Equiv.swap p q,fun w => w ∘ Equiv.swap p q,
      fun w => funext fun j => congrArg w (Equiv.swap_apply_self p q j),
      fun w => funext fun j => congrArg w (Equiv.swap_apply_self p q j)⟩
  exact Fintype.sum_equiv e _ _ (fun w => by
    change star (ψ w) * χ (e w) = star (ψ (e (e w))) * χ (e w)
    rw [show e (e w) = w from e.left_inv w])

def murphy (p : Fin n) (ψ : Cfg d n → ℂ) :=
  ∑ j ∈ Finset.Iio p, swapAction p j ψ

lemma murphy_transfer (p : Fin n) (ψ χ : Cfg d n → ℂ) :
    star ψ ⬝ᵥ murphy p χ = star (murphy p ψ) ⬝ᵥ χ := by
  simp only [murphy,star_sum,dotProduct_sum,sum_dotProduct,swap_transfer]

lemma murphy_step {p q : Fin n} (hp : p.val+1 = q.val)
    (ψ : Cfg d n → ℂ) :
    swapAction p q (murphy q ψ) = ψ + murphy p (swapAction p q ψ) := by
  have he : Finset.Iio q = insert p (Finset.Iio p) := by
    rw [Finset.insert_Iio]
    ext i; rw [Finset.mem_Iio,Finset.mem_Iic]; omega
  funext w
  simp only [swapAction,murphy,he,Finset.sum_insert (by simp : p ∉ Finset.Iio p),
    Pi.add_apply,Finset.sum_apply]
  congr 1
  · apply congrArg ψ
    funext i
    simp only [Function.comp_apply,Equiv.swap_comm q p,Equiv.swap_apply_self]
  apply Finset.sum_congr rfl
  intro r hr
  have hrp := (Finset.mem_Iio.mp hr).ne
  have hrq : r ≠ q := ((Finset.mem_Iio.mp hr).trans (show p < q by omega)).ne
  have hx : Equiv.swap p q * Equiv.swap q r = Equiv.swap p r * Equiv.swap p q := by
    rw [← Equiv.swap_mul_swap_mul_swap hrp hrq,← mul_assoc,← mul_assoc,
      Equiv.swap_mul_self,one_mul,Equiv.swap_comm r p]
  have h₁ := congrArg (fun σ : Equiv.Perm (Fin n) => ψ (w ∘ σ)) hx
  exact h₁

lemma murphy_fix {p q : Fin n} (hp : p.val+1 = q.val) {t : ℝ}
    (h₁ : murphy p ψ = (t:ℂ) • ψ) (h₂ : murphy q ψ = ((t:ℂ)+1) • ψ) :
    swapAction p q ψ = ψ := by
  have ha : ((t:ℂ)+1) • swapAction p q ψ = ψ + murphy p (swapAction p q ψ) := by
    have h := murphy_step hp ψ
    rw [h₂] at h
    exact h
  have he := congrArg (fun χ => star ψ ⬝ᵥ χ) ha
  rw [dotProduct_smul,dotProduct_add,murphy_transfer,h₁,star_smul,smul_dotProduct,
    Complex.star_def, Complex.conj_ofReal,smul_eq_mul,smul_eq_mul] at he
  have ht : star ψ ⬝ᵥ swapAction p q ψ = star ψ ⬝ᵥ ψ := by linear_combination he
  apply sub_eq_zero.mp
  apply dotProduct_star_self_eq_zero.mp
  rw [star_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,
    ←swap_transfer,swap_twice,←swap_transfer,ht]
  abel

end Kpz.ThermalState.Fusion
