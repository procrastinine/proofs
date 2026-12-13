module

public import Squeezing.GraphEnergyClippedActive

@[expose] public section

/-!
# Recovering the internal deficit from the external modes

A negative change in a flat internal band has a fixed sign. The total
weighted spectral balance forces it to be no larger in magnitude than
the positive weighted change on the external modes.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset
open scoped ComplexConjugate

variable {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
open scoped Classical
variable {A : Mode Γ → ℝ} {E g μ : ℝ}
namespace Walk
variable (p : Walk Γ)
variable {Λ : Type} [Fintype Λ] [AddCommGroup Λ] {B : Mode (Γ × Λ) → ℝ}


theorem sum_bands {f : Mode (Γ × Λ) → ℝ} {c : ℝ}
    (h : ∀ k : Mode Γ, ∀ l : Mode Λ, l ≠ 0 → f (productMode (k,l)) = c) :
    ∑ u, f u = (∑ k : Mode Γ, f (productMode (k,0))) + volume Γ * (volume Λ-1) * c := by
  have he (k : Mode Γ) : ∑ l : Mode Λ, f (productMode (k,l)) =
      f (productMode (k,0)) + (volume Λ-1)*c := by
    rw [←sum_erase_add _ _ (mem_univ (0:Mode Λ)),sum_congr rfl
      (g:=fun _ => c) (fun l hl => h k l (mem_erase.mp hl).1)]
    rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,AddChar.card_eq,nsmul_eq_mul,
      Nat.cast_sub (Nat.succ_le_of_lt Fintype.card_pos),Nat.cast_one,add_comm]
    rfl
  rw [←Equiv.sum_comp productMode,Fintype.sum_prod_type]
  simp only [he,sum_add_distrib,sum_const,card_univ,AddChar.card_eq,nsmul_eq_mul,
    volume,mul_assoc]

theorem band_size (Γ Λ : Type) [Fintype Γ] [Fintype Λ] [Nonempty Λ] :
    0 ≤ volume Γ * (volume Λ-1) := by
  have hh : 1 ≤ volume Λ := by unfold volume; exact_mod_cast Fintype.card_pos
  exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hh)

theorem hidden_loss {b : ℝ} (hf : ∀ k : Mode Γ, ∀ l : Mode Λ, l ≠ 0 →
      B (productMode (k,l)) = b) (ha : 1/4 ≤ (p.cells Λ).average B) :
    volume Γ * (volume Λ-1) * max (1/4-b) 0 ≤
      p.surplus (active B) ((p.cells Λ).average B) := by
  let a := (p.cells Λ).average B
  have he : ∑ u, (p.cells Λ).rate u * (B u-a) = 0 := by
    simp only [mul_sub,sum_sub_distrib,←Finset.sum_mul,sum_rate,a,average_eq,sub_self]
  rw [sum_bands (c:=b-a) (fun k l hl => by rw [cells_rate,hf k l hl,ite_eq_right hl,one_mul])] at he
  have ht : ∑ k : Mode Γ, (p.cells Λ).rate (productMode (k,0)) * (B (productMode (k,0))-a) ≤
      p.surplus (active B) a := by
    refine sum_le_sum fun k _ => ?_
    rw [cells_rate,ite_eq_left rfl]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (p.rate_nonneg k)
  change _ ≤ p.surplus (active B) a
  rcases le_total b (1/4:ℝ) with hb|hb
  · rw [max_eq_left (sub_nonneg.mpr hb)]
    change 1/4 ≤ a at ha
    linarith only [he,ht,mul_le_mul_of_nonneg_left ha (band_size Γ Λ)]
  rw [max_eq_right (sub_nonpos.mpr hb),mul_zero]
  exact sum_nonneg fun _ _ => mul_nonneg (p.rate_nonneg _) (le_max_right _ _)

theorem band_discrepancy {b : ℝ} (h : Valid B)
    (hf : ∀ k : Mode Γ, ∀ l : Mode Λ, l ≠ 0 → B (productMode (k,l)) = b)
    (h0 : B 0 = 1/4) (ha : 1/4 ≤ (p.cells Λ).average B) :
    ∑ u, |B u-1/4| ≤ 2*(missingSum ((p.cells Λ).average B) (active B) +
      p.surplus (active B) ((p.cells Λ).average B)) := by
  have hz : ∑ u, (B u-1/4) = 0 := by
    rw [sum_sub_distrib,h.total,sum_const,card_univ,AddChar.card_eq,nsmul_eq_mul,volume]
    ring
  have he (u : Mode (Γ × Λ)) : |B u-1/4| = B u-1/4+2*max (1/4-B u) 0 := by
    rw [abs_identity,neg_sub]
  simp only [he,sum_add_distrib,hz,zero_add,←Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [sum_bands (c:=max (1/4-b) 0) (fun k l hl => by rw [hf k l hl])]
  refine add_le_add (sum_le_sum fun k _ => ?_) (p.hidden_loss hf ha)
  by_cases hk : k = 0
  · simp [hk,productMode_zero,h0,missing]
  rw [missing,ite_eq_right hk]
  exact max_le_max (sub_le_sub ha le_rfl) le_rfl

end Walk


end Squeezing.GraphEnergy.Clipped
