module

public import Squeezing.GraphEnergyClippedMulti
public import Squeezing.RadiusCellSpin

@[expose] public section

/-!
# The common intensity of internal modes

Consider an auxiliary walk that exchanges two spins inside a cell.
Its singlet cost is zero on the symmetric spin space. Every mode with
nonconstant internal character has positive rate for this walk, so
the common-reference estimate forces their intensities to agree.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset
open scoped ComplexConjugate

variable {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
open scoped Classical
variable {A : Mode Γ → ℝ} {E g μ : ℝ}
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture
open GraphSpin.Sparse (axial)
open scoped InnerProductSpace

variable {N : ℕ} {v : Space N} {i j : Fin N}

namespace Walk
variable (p : Walk Γ)
variable {Λ : Type} [Fintype Λ] [AddCommGroup Λ] {C : ℝ}


theorem ground_active (z : p.Estimate A 0) {k : Mode Γ} (hk : 0 < p.rate k) :
    A k = p.average A := by
  have ht := p.common_dual z (fun l => if l=k then 1 else 0)
  simp only [mul_ite,ite_mul,mul_zero,zero_mul,mul_one,sum_ite_eq',mem_univ,ite_true] at ht
  have he := le_antisymm ht (sq_nonneg _)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp (sq_eq_zero_iff.mp he)).resolve_left hk.ne')).symm

omit [AddCommGroup Λ] in
theorem internal_size [Nontrivial Λ] : 0 < volume Λ-1 := by
  unfold volume
  exact sub_pos.mpr (by exact_mod_cast Fintype.one_lt_card)

def internal (Γ Λ : Type) [Fintype Γ] [Fintype Λ] [AddCommGroup Γ] [AddCommGroup Λ]
    [Nontrivial Λ] : Walk (Γ × Λ) where
  w e := if e.1 = 0 then (if e.2 = 0 then 0 else (volume Λ-1)⁻¹) else 0
  nonneg e := by
    have hu : 0 < volume Λ-1 := internal_size
    split_ifs <;> positivity
  zero := by simp
  total := by
    rw [Fintype.sum_prod_type]
    simp only [sum_ite_irrel,sum_const_zero,sum_ite_eq',mem_univ,ite_true]
    rw [←sum_erase_add _ _ (mem_univ (0:Λ)),ite_eq_left rfl,add_zero]
    rw [sum_congr rfl (g:=fun _ => (volume Λ-1)⁻¹)
      (fun l hl => ite_eq_right (mem_erase.mp hl).1)]
    rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,nsmul_eq_mul,
      Nat.cast_sub (Nat.succ_le_of_lt Fintype.card_pos),Nat.cast_one]
    exact mul_inv_cancel₀ (internal_size (Λ:=Λ)).ne'

theorem internal_rate [Nontrivial Λ] (k : Mode Γ) {l : Mode Λ} (hl : l ≠ 0) :
    0 < (internal Γ Λ).rate (productMode (k,l)) := by
  have he : (internal Γ Λ).rate (productMode (k,l)) =
      (volume Λ-1)⁻¹ * ∑ y : Λ, step y l := by
    rw [rate,Fintype.sum_prod_type]
    simp only [internal,ite_mul,zero_mul,sum_ite_irrel,sum_const_zero,sum_ite_eq',mem_univ,ite_true]
    rw [Finset.mul_sum]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : y = 0
    · simp [h,zero_step]
    simp [h,step,productMode_apply]
  have hu : ∑ y, (l y).re = 0 := by rw [←Complex.re_sum,AddChar.sum_eq_ite,ite_eq_right hl]; rfl
  rw [he]
  simp only [step,sum_sub_distrib,hu,sub_zero,sum_const,card_univ,nsmul_eq_mul,mul_one]
  exact mul_pos (inv_pos.mpr internal_size) (vol_pos Λ)

theorem internal_flat (q : Fin N ≃ Γ × Λ) (hv : ‖v‖ = 1)
    (hs : ∀ i j, (q i).1 = (q j).1 → permute (Equiv.swap i j) v = v) :
    ∃ b : ℝ, ∀ k : Mode Γ, ∀ l : Mode Λ, l ≠ 0 → structureFactor q v (productMode (k,l)) = b := by
  cases subsingleton_or_nontrivial Λ with
  | inl hn =>
    refine ⟨0,fun k l hl => ?_⟩
    exact False.elim (hl (DFunLike.ext _ _ fun x => by rw [Subsingleton.elim x 0]; simp))
  | inr hn =>
    have he : Radius.singletCost ((internal Γ Λ).matrix q) v = 0 := by
      refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
      by_cases hh : (q i).1 = (q j).1
      · simp [Radius.separation_norm,hs i j hh]
      simp [matrix_apply,internal,sub_eq_zero,Ne.symm hh]
    have hz := (internal Γ Λ).estimate q hv
    rw [he] at hz
    exact ⟨_,fun k l hl => ground_active _ hz (internal_rate k hl)⟩


theorem cell_swap (q : Fin N ≃ Γ × Λ) (g t : ℝ) (i j : Fin N) (h : (q i).1 = (q j).1) :
    let u := Radius.flow ((p.cells Λ).matrix q) (1-g) t (plusX N)
    permute (Equiv.swap i j) u = u := by
  let π := Equiv.swap i j
  let W := (p.cells Λ).matrix q
  have he (a : Fin N) : (q (π a)).1 = (q a).1 := by
    by_cases hi : a = i
    · rw [hi,show π i = j from Equiv.swap_apply_left _ _,h]
    by_cases hj : a = j
    · rw [hj,show π j = i from Equiv.swap_apply_right _ _,h]
    rw [show π a = a from Equiv.swap_apply_of_ne_of_ne hi hj]
  have hh (a b : Fin N) : W (π a) (π b) = W a b := by
    simp only [W,matrix_apply,cells,Prod.fst_sub,he]
  have hv := (Mixed.propagator_commutes (Radius.Cells.commute_H hh (1-g)).symm t).symm
  exact DFunLike.congr_fun hv.eq (plusX N)

theorem cell_flat (q : Fin N ≃ Γ × Λ) (g t : ℝ) :
    let u := Radius.flow ((p.cells Λ).matrix q) (1-g) t (plusX N)
    ∃ b : ℝ, ∀ k : Mode Γ, ∀ l : Mode Λ, l ≠ 0 → structureFactor q u (productMode (k,l)) = b :=
  internal_flat q (by rw [Radius.flow_norm,plusX_norm]) (p.cell_swap q g t)

end Walk


end Squeezing.GraphEnergy.Clipped
