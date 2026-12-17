import Kpz.ThermalState.FusionRowCriterion

/-!
# The rectangular relations in either row order

The two sums formed by adjoining a position of one row to the other
agree since the rows have equal size. Their individual terms are
positive on symmetric tensors. This gives the relations also when
the added position precedes the entire row.
-/

noncomputable section

open Kpz.Lax Matrix Equiv Finset Kpz.Profile.Scatter
open scoped BigOperators ComplexOrder

namespace Kpz.ThermalState.Fusion

variable {d b m : ℕ} {ψ : Cfg d (b*m) → ℂ}

lemma rowSum_comm (r t : Fin b) (ψ : Cfg d (b*m) → ℂ) :
    ∑ p ∈ rowSlots m t, rowSum p (rowSlots m r) ψ =
    ∑ q ∈ rowSlots m r, rowSum q (rowSlots m t) ψ := by
  simp only [rowSum,sum_add_distrib,sum_const,row_size]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun q _ => sum_congr rfl fun p _ => ?_
  unfold swapAction
  rw [Equiv.swap_comm p q]

lemma OnPath.relation (h : OnPath ψ) (hb : b ≤ d)
    {p : Fin (b*m)} {r : Fin b} (hr : p.divNat ≠ r) :
    rowSum p (rowSlots m r) ψ = 0 := by
  have hs := h.symmetric hb
  rcases hr.lt_or_gt with hl|hl
  · have hv : ∑ q ∈ rowSlots m p.divNat, rowSum q (rowSlots m r) ψ = 0 := by
      rw [rowSum_comm]
      refine sum_eq_zero fun q hq => hs.vanish h.total q _ (mem_Iio.mpr ?_)
      rwa [mem_rowSlots.mp hq]
    have hn (q : Fin (b*m)) (hq : q ∈ rowSlots m p.divNat) : q ∉ rowSlots m r :=
      fun he => hr ((mem_rowSlots.mp hq).symm.trans (mem_rowSlots.mp he))
    have hh (q : Fin (b*m)) (hq : q ∈ rowSlots m p.divNat) :
        0 ≤ star ψ ⬝ᵥ rowSum q (rowSlots m r) ψ :=
      rowSum_nonneg (hn q hq) (hs.within r)
    have hp : p ∈ rowSlots m p.divNat := mem_rowSlots.mpr rfl
    apply rowSum_zero (hn p hp) (hs.within r)
    apply (sum_eq_zero_iff_of_nonneg hh).mp _ p hp
    rw [← dotProduct_sum,hv,dotProduct_zero]
  · exact hs.vanish h.total _ _ (mem_Iio.mpr hl)

end Kpz.ThermalState.Fusion
