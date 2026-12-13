module

public import Squeezing.GraphEnergyClippedWeight

@[expose] public section

/-!
# A finite set of exchangeable spins in each cell

Resampling the internal coordinate uniformly gives one flat band of
modes for each nonconstant internal character. Those bands contribute
zero to the centered inverse trace with coefficient one.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset
open scoped ComplexConjugate

variable {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
open scoped Classical
variable {A : Mode Γ → ℝ} {E g μ : ℝ}
variable {Λ : Type} [Fintype Λ] [AddCommGroup Λ]


def productMode : Mode Γ × Mode Λ ≃ Mode (Γ × Λ) where
  toFun k :=
    { toFun := fun x => k.1 x.1 * k.2 x.2
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y => by
        simp only [Prod.fst_add,Prod.snd_add,AddChar.map_add_eq_mul]
        ring }
  invFun k :=
    (⟨fun x => k (x,0),k.map_zero_eq_one,fun x y => by
      rw [←k.map_add_eq_mul,Prod.mk_add_mk,zero_add]⟩,
     ⟨fun y => k (0,y),k.map_zero_eq_one,fun x y => by
      rw [←k.map_add_eq_mul,Prod.mk_add_mk,zero_add]⟩)
  left_inv k := by
    refine Prod.ext (DFunLike.ext _ _ fun _ => ?_) (DFunLike.ext _ _ fun _ => ?_) <;> simp
  right_inv k := by
    refine DFunLike.ext _ _ fun x => ?_
    change k (x.1,0) * k (0,x.2) = k x
    rw [←k.map_add_eq_mul,Prod.mk_add_mk,zero_add,add_zero]

omit [Fintype Γ] [Fintype Λ] in
theorem productMode_apply (k : Mode Γ) (l : Mode Λ) (x : Γ) (y : Λ) :
    productMode (k,l) (x,y) = k x * l y := rfl

omit [Fintype Γ] [Fintype Λ] in
theorem productMode_zero : productMode ((0,0) : Mode Γ × Mode Λ) = 0 := by
  exact DFunLike.ext _ _ fun x => by
    obtain ⟨i,j⟩ := x
    simp [productMode_apply]

namespace Walk
variable (p : Walk Γ)

def cells (Λ : Type) [Fintype Λ] [AddCommGroup Λ] : Walk (Γ × Λ) where
  w e := p.w e.1 / volume Λ
  nonneg e := div_nonneg (p.nonneg _) (vol_pos Λ).le
  zero := by simp [p.zero]
  total := by
    rw [Fintype.sum_prod_type]
    simp only [sum_const,card_univ,nsmul_eq_mul,←show volume Λ = (Fintype.card Λ:ℝ) from rfl,
      mul_div_cancel₀ _ (vol_pos Λ).ne',p.total]

theorem cells_rate (k : Mode Γ) (l : Mode Λ) :
    (p.cells Λ).rate (productMode (k,l)) = if l = 0 then p.rate k else 1 := by
  have he (x : Γ) : ∑ y : Λ, step (x,y) (productMode (k,l)) =
      volume Λ * (if l = 0 then step x k else 1) := by
    simp only [step,productMode_apply,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
      mul_one,←Complex.re_sum,←Finset.mul_sum,AddChar.sum_eq_ite]
    split <;> simp [volume]
    ring
  rw [rate,Fintype.sum_prod_type]
  simp only [cells,←Finset.mul_sum,he,←mul_assoc,div_mul_cancel₀ _ (vol_pos Λ).ne']
  split <;> simp_all only [ite_true,ite_false,rate,mul_one,p.total]

theorem cells_connected (hp : p.connected) (Λ : Type) [Fintype Λ] [AddCommGroup Λ] :
    (p.cells Λ).connected := by
  intro m hm
  obtain ⟨⟨k,l⟩,rfl⟩ := productMode.surjective m
  rw [cells_rate]
  split
  · rename_i h
    apply hp
    rintro rfl
    rw [h,productMode_zero] at hm
    exact hm rfl
  exact zero_lt_one


theorem cells_cost (Λ : Type) [Fintype Λ] [AddCommGroup Λ] :
    (p.cells Λ).inverseCost 1 = p.inverseCost 1 := by
  rw [inverseCost,←Equiv.sum_comp productMode,Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_eq_single (0:Mode Λ)]
  · simp only [offset,cells_rate,ite_true]
    by_cases hk : k = 0
    · simp [hk,productMode_zero]
    have h : productMode (k,(0:Mode Λ)) ≠ 0 := by
      rw [←productMode_zero (Γ:=Γ) (Λ:=Λ),Ne,Equiv.apply_eq_iff_eq]
      simp [hk]
    rw [ite_eq_right h,ite_eq_right hk]
  · intro l _ hl
    simp [offset,cells_rate,hl]
  simp

theorem cells_inverse (k : Mode Γ) (l : Mode Λ) (μ : ℝ) :
    (p.cells Λ).inverse μ (productMode (k,l)) =
      if l = 0 then p.inverse μ k else (1+μ)⁻¹ := by
  have he : productMode (k,l) = 0 ↔ k = 0 ∧ l = 0 := by
    rw [←productMode_zero (Γ:=Γ) (Λ:=Λ),Equiv.apply_eq_iff_eq,Prod.mk.injEq]
  simp only [inverse,he,cells_rate]
  by_cases hl : l = 0 <;> simp [hl]

theorem cells_trace (Λ : Type) [Fintype Λ] [AddCommGroup Λ] (μ : ℝ) :
    (p.cells Λ).trace μ = p.trace μ + volume Γ * ((volume Λ-1)*(1+μ)⁻¹) := by
  rw [trace,←Equiv.sum_comp productMode,Fintype.sum_prod_type]
  have he (k : Mode Γ) : ∑ l : Mode Λ, (p.cells Λ).inverse μ (productMode (k,l)) =
      p.inverse μ k + (volume Λ-1)*(1+μ)⁻¹ := by
    rw [←sum_erase_add _ _ (mem_univ (0:Mode Λ)),cells_inverse,ite_eq_left rfl]
    rw [sum_congr rfl (g:=fun _ => (1+μ)⁻¹)
      (fun l hl => by rw [cells_inverse,ite_eq_right (mem_erase.mp hl).1])]
    rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,AddChar.card_eq,nsmul_eq_mul,
      Nat.cast_sub (Nat.succ_le_of_lt Fintype.card_pos),Nat.cast_one,add_comm]
    rfl
  simp only [he,sum_add_distrib,sum_const,card_univ,AddChar.card_eq,nsmul_eq_mul]
  rfl

end Walk


end Squeezing.GraphEnergy.Clipped
