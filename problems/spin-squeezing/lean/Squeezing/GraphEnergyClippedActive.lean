module

public import Squeezing.GraphEnergyClippedInternal

@[expose] public section

/-!
# Restriction to spins summed within each cell

External modes are characters constant in the slot coordinate.
Restricting the multiplier to those modes keeps the number of cells
as the dimension in the inverse trace estimate.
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


def active (B : Mode (Γ × Λ) → ℝ) (k : Mode Γ) := B (productMode (k,0))

def external (h : Mode Γ → ℝ) (u : Mode (Γ × Λ)) :=
  if (productMode.symm u).2 = 0 then h (productMode.symm u).1 else 0

theorem active_dual (z : (p.cells Λ).Estimate B E) (h : Mode Γ → ℝ) :
    (∑ k, p.rate k * h k * ((p.cells Λ).average B-active B k))^2 ≤
      9*E*p.expense (active B) h := by
  have hu := (p.cells Λ).common_dual z (external h)
  rw [expense,←Equiv.sum_comp productMode,←Equiv.sum_comp productMode
    (fun u => (p.cells Λ).rate u * (external h u)^2 * (4*B u+2)),
    Fintype.sum_prod_type,Fintype.sum_prod_type] at hu
  simpa only [external,Equiv.symm_apply_apply,mul_ite,ite_mul,ite_pow,zero_mul,mul_zero,
    zero_pow (by norm_num : (2:ℕ) ≠ 0),sum_ite_eq',mem_univ,ite_true,cells_rate,active,expense]
    using hu

def missing (a : ℝ) (A : Mode Γ → ℝ) (k : Mode Γ) :=
  if k = 0 then 0 else max (a-A k) 0

def missingSum (a : ℝ) (A : Mode Γ → ℝ) := ∑ k, missing a A k

theorem active_loss (hp : p.connected) (z : (p.cells Λ).Estimate B E) :
    (missingSum ((p.cells Λ).average B) (active B))^2 ≤ 36*E*p.trace 0 := by
  let a := (p.cells Λ).average B
  let h := fun k : Mode Γ => if active B k < a then p.inverse 0 k else 0
  have ha : a ≤ 1/2 := (p.cells Λ).average_le z.toValid
  have he (k : Mode Γ) : p.rate k * h k * (a-active B k) = missing a (active B) k := by
    by_cases hk : k = 0
    · simp [missing,hk,p.rate_zero]
    simp only [missing,ite_eq_right hk,h,inverse,add_zero]
    split
    · rename_i hx
      rw [mul_inv_cancel₀ (hp k hk).ne',one_mul,max_eq_left (sub_nonneg.mpr hx.le)]
    rename_i hx
    rw [mul_zero,zero_mul,max_eq_right (sub_nonpos.mpr (le_of_not_gt hx))]
  have hb (k : Mode Γ) : p.rate k * (h k)^2 * (4*active B k+2) ≤ 4*p.inverse 0 k := by
    by_cases hk : k = 0
    · simp [hk,p.rate_zero,inverse]
    have hr := hp k hk
    simp only [h,inverse,ite_eq_right hk,add_zero]
    split
    · rename_i hx
      field_simp
      linarith only [ha,hx]
    simp
    positivity
  have ht := p.active_dual z h
  rw [sum_congr rfl (fun k _ => he k)] at ht
  have hv := sum_le_sum (s:=univ) fun k _ => hb k
  rw [←Finset.mul_sum] at hv
  exact ht.trans ((mul_le_mul_of_nonneg_left hv
    (mul_nonneg (by norm_num) z.energy)).trans_eq (by unfold trace; ring))

def surplus (A : Mode Γ → ℝ) (a : ℝ) := ∑ k, p.rate k * max (A k-a) 0

theorem active_surplus (z : (p.cells Λ).Estimate B E) :
    let a := (p.cells Λ).average B
    (p.surplus (active B) a)^2 ≤ 36*E*(p.surplus (active B) a + volume Γ) := by
  let a := (p.cells Λ).average B
  let h := fun k : Mode Γ => if a < active B k then (-1:ℝ) else 0
  have ha : a ≤ 1/2 := (p.cells Λ).average_le z.toValid
  have he (k : Mode Γ) : p.rate k * h k * (a-active B k) = p.rate k * max (active B k-a) 0 := by
    unfold h
    split
    · rename_i hx
      rw [max_eq_left (sub_nonneg.mpr hx.le)]
      ring
    rename_i hx
    rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt hx)),mul_zero,zero_mul]
  have hb (k : Mode Γ) : p.rate k * (h k)^2 * (4*active B k+2) ≤
      4*(p.rate k*max (active B k-a) 0+p.rate k) := by
    unfold h
    split
    · rename_i hx
      rw [max_eq_left (sub_nonneg.mpr hx.le)]
      linarith only [mul_le_mul_of_nonneg_right ha (p.rate_nonneg k)]
    rename_i hx
    rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt hx))]
    linarith only [p.rate_nonneg k]
  have ht := p.active_dual z h
  rw [sum_congr rfl (fun k _ => he k)] at ht
  have hv := sum_le_sum (s:=univ) fun k _ => hb k
  rw [←Finset.mul_sum,sum_add_distrib,p.sum_rate] at hv
  change p.surplus (active B) a ^2 ≤ 36*E*(p.surplus (active B) a + volume Γ)
  exact ht.trans ((mul_le_mul_of_nonneg_left hv
    (mul_nonneg (by norm_num) z.energy)).trans_eq (by unfold surplus; ring))

end Walk


end Squeezing.GraphEnergy.Clipped
