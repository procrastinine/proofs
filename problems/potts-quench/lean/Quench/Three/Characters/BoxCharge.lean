module

public import Quench.Potts.Marks.BoxExpansion
public import Quench.Three.Characters.CycleBasis

/-!
# Charge selection for a local neutral observable

The global cyclic relabelling commutes with the insertion.
Consequently a spectral weight with neutral exterior can
only pair with another neutral state.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Modular

open Matrix SpinTorus Spectral
variable {n j : ℕ}
local notation "X" => (Fin n → Colour)
local notation "U" => Twist.global (Fin n) (finRotate 3)

theorem cycle_shift (K : Level n) (x : X) : K.v ((U).symm x) = K.charge * K.v x := by
  have hx (y : X) : (fun i => y i+1) = x ↔ y = (U).symm x := by
    rw [Equiv.eq_symm_apply]
    simp [funext_iff,Twist.global_apply,finRotate_apply]
  have he := congrFun K.cycle x
  simp only [mulVec,dotProduct,colourShift,Matrix.of_apply,hx,ite_mul,one_mul,zero_mul,
    sum_ite_eq',mem_univ,ite_true] at he
  exact he

variable [NeZero n]

theorem CycleBasis.charge_rule (R : CycleBasis n) {Y : BoxMark Colour j}
    (h : Y.neutral (finRotate 3)) {a b : X} (ha : (R.level a).Neutral)
    (hb : ¬(R.level b).Neutral) : R.boxEntry normalization Y a b = 0 := by
  have he := R.element_perm (Y.matrix normalization 0) a b U
    (cycle_shift (R.level a)) (cycle_shift (R.level b))
  rw [Y.matrix_global calibrated _ h,show (R.level a).charge = 1 from ha,star_one,one_mul] at he
  by_contra hn
  exact hb (mul_right_cancel₀ hn (he.symm.trans (one_mul _).symm))

omit [NeZero n] in
theorem box_rule (a b : Label) (ha : a.Neutral) (hb : ¬b.Neutral) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ [NeZero n] (R : CycleBasis n)
      {j : ℕ} (Y : BoxMark Colour j), Y.neutral (finRotate 3) →
      ∀ x ∈ window R.toRowSpectrum a, ∀ y ∈ window R.toRowSpectrum b,
        R.boxEntry normalization Y x y = 0 := by
  filter_upwards [a.matching_sector,b.matching_sector] with m h₁ h₂
  intro _ R j Y h x hx y hy
  exact R.charge_rule h
    ((h₁ (R.level x) ((mem_window R.toRowSpectrum a x).mp hx)).mpr ha)
    (fun he => hb ((h₂ (R.level y) ((mem_window R.toRowSpectrum b y).mp hy)).mp he))

end Quench.Potts.Three.Modular
