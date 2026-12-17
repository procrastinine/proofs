import Kpz.ThermalState.FusionSlotSymmetry

/-!
# The rectangular content sum

The first and second moments of the box contents give a zero
sum of squares for the transpositions incident to each slot.
-/

noncomputable section

open Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Yangian Kpz.ThermalVertex
open Kpz.Profile.Scatter Matrix Finset Equiv
open scoped Topology BigOperators Kronecker

namespace Kpz.ThermalState.Fusion

variable {n d a s b m : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    {p q : Fin n}

private theorem index_sum (l : ℕ) :
    ∑ j : Fin l, (j.val:ℂ) = (l:ℂ)*(l-1)/2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (j:ℂ)) l]
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ,ih]
    push_cast
    ring

private theorem square_sum (l : ℕ) :
    ∑ j : Fin l, (j.val:ℂ)^2 = (l:ℂ)*(l-1)*(2*l-1)/6 := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (j:ℂ)^2) l]
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ,ih]
    push_cast
    ring

lemma sum_content (b m : ℕ) :
    ∑ p, pathContents b m p = (b:ℂ)*m*((m:ℂ)-b)/2 := by
  let f (p : Fin b × Fin m) := (p.2.val:ℂ) - p.1.val
  let e : Fin (b*m) ≃ Fin b × Fin m := finProdFinEquiv.symm
  have he (p : Fin (b*m)) : pathContents b m p = f (e p) := by
    rw [pathContents,content,Complex.ofReal_sub,Complex.ofReal_natCast,Complex.ofReal_natCast]
    rfl
  rw [sum_congr rfl (fun p _ => he p),e.sum_comp f,Fintype.sum_prod_type]
  simp only [f,sum_sub_distrib,index_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum]
  ring

lemma sum_content_sq (b m : ℕ) :
    ∑ p, (pathContents b m p)^2 =
      (b:ℂ)*m*(((m:ℂ)^2+b^2-2)/12 + ((m:ℂ)-b)^2/4) := by
  let f (p : Fin b × Fin m) := ((p.2.val:ℂ) - p.1.val)^2
  let e : Fin (b*m) ≃ Fin b × Fin m := finProdFinEquiv.symm
  have he (p : Fin (b*m)) : (pathContents b m p)^2 = f (e p) := by
    rw [pathContents,content,Complex.ofReal_sub,Complex.ofReal_natCast,Complex.ofReal_natCast]
    rfl
  rw [sum_congr rfl (fun p _ => he p),e.sum_comp f,Fintype.sum_prod_type]
  simp only [f,sub_sq,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,
    square_sum,index_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem rectangle_sum (b m : ℕ) :
    ∑ p : Fin (b*m), (3 * (pathContents b m p)^2 - (p.val:ℂ) -
      4 * ((m:ℂ)-b) * pathContents b m p + ((m:ℂ)-b)^2) = 0 := by
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← Finset.mul_sum,
    ← Finset.mul_sum,sum_content,sum_content_sq,index_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

end Kpz.ThermalState.Fusion
