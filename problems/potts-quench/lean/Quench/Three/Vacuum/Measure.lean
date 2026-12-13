module

public import Quench.Three.Spin.Heights
public import Quench.Three.Spin.Rotatable
public import Quench.Thermal.Crossing.Atomic

/-!
# The transfer law seen by a microscopic spin
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Magnetic

open Modular
open scoped Real

variable {w : ℕ → Weights} {u C a r θ t : ℝ} {j : ℕ} {z : ℂ}

open MeasureTheory Thermal

def transferLabel (a : Label) : Transfer := ⟨Real.toNNReal (energy a),-a.spin⟩

theorem transferLabel_height (a : Label) : ((transferLabel a).1:ℝ) = energy a :=
  Real.coe_toNNReal _ (energy_nonneg a)

def spinLaw (v : Weights) := WindowGrowth.measure (fun i => v (origin,i)) transferLabel

theorem transferLabel_offsets (a : Label) (ha : ¬ (a.family = 0 ∨ a.family = 1)) :
    ClassAt (2*Tower.magnetic.α) (transferLabel a) ∨
      ClassAt (2*Tower.magnetic.β) (transferLabel a) := by
  have h (x : ℝ) (hx : ((number a.family:ℝ)+1)/15 = x) :
      ClassAt x (transferLabel a) := by
    refine ⟨a.left,?_⟩
    rw [transferLabel_height,energy_eq,hx]
    simp only [transferLabel,Label.spin]
    push_cast
    ring
  obtain ⟨i,m,n⟩ := a
  fin_cases i <;> norm_num at ha
  · exact .inl (h _ (by norm_num [Tower.magnetic,number]))
  exact .inr (h _ (by norm_num [Tower.magnetic,number]))

namespace Rotatable

variable {v : Weights} (h : Rotatable v w u)
include h

theorem transfer (hu : 0 ≤ u) : TransferGrowth (spinLaw v) u := by
  obtain ⟨C,hC,hg⟩ := h.vacuum
  exact WindowGrowth.growth ⟨C,hC.le,fun H hH s hs =>
    hg H hH s fun i hi => by rw [← transferLabel_height]; exact hs i hi⟩
      hu (fun _ => h.nonneg _)

theorem spatial_sum (hu : 0 ≤ u) (θ : ℝ) (hz : 0 < z.re) (s : ℂ) :
    spatial (spinLaw v) θ z =
      ∑' a, (v (origin,a):ℂ)*kernel s z θ (origin,a) := by
  rw [spinLaw,WindowGrowth.wave (h.transfer hu) (fun i => h.nonneg (origin,i)) θ hz]
  refine tsum_congr fun a => ?_
  rw [transferWave,transferLabel_height,kernel,energy_origin,spin_origin]
  simp only [transferLabel,Int.cast_neg,Int.cast_zero,Complex.ofReal_zero,mul_zero,zero_sub,
    neg_mul]

end Rotatable

namespace Control

variable (h : Control w u)
include h

theorem offsets : TwoOffsets (spinLaw (w 0)) Tower.magnetic := by
  refine WindowGrowth.support fun a ha => ⟨?_,transferLabel_offsets a
    (fun h₀ => ha (h.neutral _ h₀))⟩
  rw [transferLabel_height]
  simp only [transferLabel,Int.cast_neg,abs_neg,Tower.magnetic]
  linarith [cone a]

theorem transfer (hu : 0 ≤ u) : TransferGrowth (spinLaw (w 0)) u :=
  h.rotatable.transfer hu

theorem spatial_sum (hu : 0 ≤ u) (θ : ℝ) (hz : 0 < z.re) (s : ℂ) :
    spatial (spinLaw (w 0)) θ z =
      ∑' a, (w 0 (origin,a):ℂ)*kernel s z θ (origin,a) :=
  h.rotatable.spatial_sum hu θ hz s

end Control

end Quench.Potts.Three.Magnetic
end
