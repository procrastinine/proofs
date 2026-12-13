module

public import Quench.Potts.RowCharges
public import Quench.Three.Fusion.Level

/-!
# A first excitation in the three-colour fusion basis

Each positive energy gap dominates a positive gap on a charged line
at zero momentum. The selected line also has a nonzero matrix element
against the uniform spin.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Spectral

open Matrix

variable {n : ℕ} (Ω : Vacuum (finRotate n) Colour)

theorem first_of_charge (hn : 0 < n) {ζ : ℂ} (hζ : ζ^3 = 1) (hne : ζ ≠ 1) :
    ∃ L : Level n, Ω.energy < L.energy ∧
      (∀ K : RowLine Colour (finRotate n), Ω.energy < K.energy → L.energy ≤ K.energy) ∧
      L.charge = ζ ∧ L.momentum = 0 ∧ Ω.uniformSpin (characterSpin 3 ζ) ⬝ᵥ L.v ≠ 0 := by
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨L,hL,hl,hc,hm,ho⟩ := Ω.first_charge (by decide) hζ hne
  rw [relabel_three] at hc
  have hv := L.value_eq hc
  let K : Level n := ⟨L,by rw [hv]; exact hc⟩
  exact ⟨K,hL,hl,hv,hm,ho⟩

theorem charged_first (hn : 0 < n) :
    ∃ L : Level n, ¬ L.Neutral ∧ L.momentum = 0 ∧ Ω.energy < L.energy ∧
      ∀ K : RowLine Colour (finRotate n), Ω.energy < K.energy → L.energy ≤ K.energy := by
  obtain ⟨hp,hne⟩ := principal_charge (show 2 ≤ 3 by decide)
  obtain ⟨L,hL,hl,hc,hm,_⟩ := first_of_charge Ω hn hp hne
  exact ⟨L,fun h => hne (hc.symm.trans h),hm,hL,hl⟩

theorem charged_gap (hn : 0 < n) {l : ℝ} (hl : 0 ≤ l) (hl' : l < Real.pi/2) :
    ∃ L : Level n, ¬ L.Neutral ∧ L.momentum = 0 ∧ 0 < L.gap Ω l ∧
      ∀ K : RowLine Colour (finRotate n), 0 < K.gap Ω l → L.gap Ω l ≤ K.gap Ω l := by
  obtain ⟨L,hc,hm,he,hmin⟩ := charged_first Ω hn
  have hv := velocity_pos hl hl'
  refine ⟨L,hc,hm,div_pos (sub_pos.mpr he) hv,fun K hk => ?_⟩
  rw [RowLine.gap, lt_div_iff₀ hv, zero_mul, sub_pos] at hk
  exact div_le_div_of_nonneg_right (sub_le_sub_right (hmin K hk) _) hv.le

end Quench.Potts.Three.Spectral
