import Kpz.ThermalState.FusionOrbit

/-!
# The physical Casimir ratio as a coefficient sum
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


/-- Ratio between the spin traces at an arbitrary rectangle and the box. -/
def ratio (d b m : ℕ) : ℂ :=
  area d b * ((m:ℂ)*(m+d)) / ((d:ℂ)^2-1)

lemma ratio_one (hd : 2 ≤ d) : ratio d 1 1 = 1 := by
  have hn : (d:ℂ)^2-1 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (show d^2 ≠ 1 by nlinarith))
  rw [ratio,area]
  field_simp
  ring

lemma ratio_height (b : Jet.Plane d) (m : ℕ) :
    ratio d (b.val+2) m = 2*ratio d (b.val+1) m -
      (amplitude b:ℂ)⁻¹ * (2 * ratio d (b.val+1) m) - ratio d b.val m := by
  have hn : (amplitude b:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (amplitude_one b)).ne'
  have hh : (amplitude b:ℂ)⁻¹ * (2 * ratio d (b.val+1) m) =
      2 * ((m:ℂ)*(m+d)) / ((d:ℂ)^2-1) := by
    rw [ratio,area_eq,← mul_div_assoc,← mul_div_assoc,←mul_assoc,←mul_assoc,
      mul_comm _ (2:ℂ),mul_assoc 2,inv_mul_cancel₀ hn,mul_one]
  rw [hh]
  unfold ratio area
  push_cast;ring

lemma ratio_width (d b m : ℕ) :
    ratio d b (m+2) = 2 * ratio d b (m+1) +
      (size d m:ℂ)⁻¹ * (2 * ratio d b (m+1)) - 0 - ratio d b m := by
  have hn : (size d m:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (size_pos _ _).ne'
  have hh : (size d m:ℂ)⁻¹ * (2 * ratio d b (m+1)) =
      2 * area d b / ((d:ℂ)^2-1) := by
    rw [ratio,← mul_div_assoc,← mul_div_assoc,
      show ((m+1:ℕ):ℂ)*((m+1:ℕ)+d)=(size d m:ℂ) by unfold size; push_cast; rfl,
      ←mul_assoc 2,mul_comm (2 * area d b),←mul_assoc,inv_mul_cancel₀ hn,one_mul]
  rw [hh]
  unfold ratio
  push_cast;ring

namespace Resolvent

variable (R : Resolvent d)

lemma total_height (hd : 2 ≤ d) (b : ℕ) (hb : b < d) :
    Total (R.value b 1) (ratio d b 1) := by
  induction b using Nat.twoStepInduction with
  | zero =>
    rw [R.height_zero,show ratio d 0 1 = 0 by simp [ratio,area]]
    exact Total.zero
  | one =>
    rw [R.fundamental,ratio_one hd]
    exact Total.seed
  | more b h₀ h₁ =>
    let t : Jet.Plane d := ⟨b,by omega⟩
    have g := h₁ (by omega)
    rw [R.height_step t,ratio_height t]
    exact (g.across.sub (g.lateral.smul _)).sub (h₀ (by omega))

theorem total (hd : 2 ≤ d) (b m : ℕ) (hb : b < d) :
    Total (R.value b m) (ratio d b m) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    rw [R.width_zero,show ratio d b 0 = 0 by simp [ratio]]
    exact Total.zero
  | one => exact R.total_height hd b hb
  | more m h₀ h₁ =>
    rw [R.width_step,ratio_width]
    exact ((h₁.across.add (h₁.lateral.smul _)).sub (Total.point _ _ _)).sub h₀

end Resolvent

theorem LaplaceData.total {X : Layers d} {M : Means} {b m : ℕ}
    (h : LaplaceData X M b m) (he : TraceRelation d M) (hd : 2 ≤ d) (hb : b < d) :
    Total (weighted X) (ratio d b m) := by
  rw [h.identify he]
  exact Resolvent.total _ hd _ _ hb

end Kpz.ThermalState.Fusion
