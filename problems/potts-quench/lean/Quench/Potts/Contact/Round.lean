module

public import Quench.Potts.Contact.Powers

/-!
# Rounding the periods before taking shrinking block limits
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Contact

open Real ThermalTest

variable {a b d r x y : ℝ}

def width (x : ℝ) (n : ℕ) := ⌊x*n⌋₊

def scale (a : ℝ) (n : ℤ) := a*(4/3:ℝ)^n

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ}

theorem scale_pos (ha : 0 < a) (n : ℤ) : 0 < scale a n := by unfold scale; positivity

theorem smaller (ha : 0 < a) (n : ℤ) : scale a n < scale a (n+1) := by
  rw [scale,scale,zpow_add₀ (by norm_num : (4/3:ℝ) ≠ 0),zpow_one,← mul_assoc]
  exact lt_mul_of_one_lt_right (by positivity) (by norm_num)

theorem consecutive (n : ℤ) : scale a (n+1) = scale a n*(4/3) := by
  rw [scale,scale,zpow_add₀ (by norm_num : (4/3:ℝ) ≠ 0),zpow_one,mul_assoc]

theorem width_le (hm : x ≤ y) (n : ℕ) : width x n ≤ width y n :=
  Nat.floor_mono (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _))

theorem width_one (n : ℕ) : width 1 n = n := by simp [width]

theorem width_large (hn : Tendsto N l atTop) (ha : 0 < a) :
    Tendsto (fun i => width a (N i)) l atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_natCast_atTop_atTop.comp hn).const_mul_atTop ha)

theorem width_ratio (hn : Tendsto N l atTop) (ha : 0 < a) :
    Ratio l (fun i => width a (N i)) N a := by
  have hl : Tendsto (fun i => a*(N i:ℝ)) l atTop :=
    (tendsto_natCast_atTop_atTop.comp hn).const_mul_atTop ha
  have ht := (tendsto_nat_floor_div_atTop.comp hl).mul_const a
  rw [one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  simp only [Function.comp_apply,width]
  field_simp

theorem width_relative (hn : Tendsto N l atTop) (ha : 0 < a) (hb : 0 < b) :
    Ratio l (fun i => width a (N i)) (fun i => width b (N i)) (a/b) :=
  (width_ratio hn ha).scale (width_ratio hn hb) hb hn

/-- The outer limit is over the fraction δ of the reference length.
For each δ the reference length first grows to infinity. -/
def blocks : Filter (ℝ × ℕ) :=
  (𝓝[>] (0:ℝ)).bind fun δ => (atTop : Filter ℕ).map (Prod.mk δ)

theorem blocks_iff {P : ℝ × ℕ → Prop} :
    (∀ᶠ z in blocks, P z) ↔ ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, P (δ,n) := by
  simp only [blocks,eventually_bind,eventually_map]

instance : blocks.NeBot := by
  constructor
  intro h
  have he : ∀ᶠ z in blocks, False := by rw [h]; simp
  obtain ⟨δ,hδ⟩ := (blocks_iff.mp he).exists
  exact hδ.exists.choose_spec

def family := Ultrafilter.of blocks

theorem eventually_family {P : ℝ × ℕ → Prop}
    (h : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, P (δ,n)) : ∀ᶠ z in family, P z :=
  (blocks_iff.mpr h).filter_mono (Ultrafilter.of_le _)

end Quench.Potts.Contact
end
