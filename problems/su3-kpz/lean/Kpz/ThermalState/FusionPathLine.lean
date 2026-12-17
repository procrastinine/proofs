import Kpz.ThermalState.FusionRowCriterion

/-!
# Uniqueness of a highest vector on the rectangular path

If the first wrong letter were smaller, its entire row would
already occur to the left, and symmetrizing with that row would
preserve the coefficient up to a nonzero factor. This contradicts
the row criterion. The raising equations then imply that evaluation
on the row word is injective even before the weight is known.
-/

noncomputable section

open Kpz.Lax Matrix Equiv Finset Kpz.Profile.Scatter
open scoped BigOperators ComplexOrder

namespace Kpz.ThermalState.Fusion

variable {d b m : ℕ} {ψ : Cfg d (b*m) → ℂ}

variable {χ : Cfg d (b*m) → ℂ}

lemma OnPath.first (h : OnPath ψ) (hb : b ≤ d)
    {w : Cfg d (b*m)} (hw : ψ w ≠ 0) (p : Fin (b*m))
    (ht : ∀ j < p, w j = row hb j) (hp : w p ≠ row hb p) : row hb p < w p := by
  refine lt_of_not_ge ?_
  intro hle
  have hl : (w p).val < p.divNat.val := show w p < row hb p from lt_of_le_of_ne hle hp
  let r : Fin b := ⟨(w p).val,hl.trans p.divNat.isLt⟩
  have hr : r ∈ Iio p.divNat := mem_Iio.mpr hl
  have same (q : Fin (b*m)) (hq : q ∈ rowSlots m r) : swapAction p q ψ w = ψ w := by
    have hq' := mem_rowSlots.mp hq
    have hqp : q < p := lt_of_not_ge fun he => hl.not_ge ((div_mono he).trans_eq hq')
    have eq : w q = w p := by rw [ht q hqp,row,hq']; rfl
    apply congrArg ψ
    funext x
    by_cases h₁ : x = p
    · subst x
      simp [eq]
    by_cases h₂ : x = q
    · subst x
      simp [eq]
    simp [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  have he := congrFun ((h.symmetric hb).vanish h.total p r hr) w
  simp only [rowSum,Pi.add_apply,Finset.sum_apply,Pi.zero_apply] at he
  rw [sum_congr rfl same,Finset.sum_const,nsmul_eq_mul,← one_add_mul] at he
  exact mul_ne_zero (by positivity) hw he

lemma OnPath.highest_nonzero (h : OnPath ψ) (hb : b ≤ d) (hn : ψ ≠ 0)
    (hk : ∀ i j, i < j → Gfull d (b*m) i j *ᵥ ψ = 0) :
    ψ (row hb) ≠ 0 := by
  refine RaisesFrom.sorted_nonzero ⟨hk,?_,h.first hb⟩ hn
  intro i j hij w
  have he : i.divNat = j.divNat := Fin.ext (congrArg (fun v : Fin d => v.val) hij)
  exact congrFun (h.symmetric hb i j he) w

end Kpz.ThermalState.Fusion
