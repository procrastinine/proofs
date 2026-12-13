import Kpz.Profile.ScatterGaugeFundamental
import Kpz.Profile.ScatterGaugeShift

/-!
# Small fundamental rows under a moving spectral origin

Positive rapidities below one eighth of the row width give a uniform
estimate on the effect of moving the origin. The variation of the
row variance is small relative to the variance before motion.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily
open scoped ProbabilityTheory
namespace Kpz.Profile.Gauge
open Scatter Cut Cut.Contact Cut.Contact.Scales Optical

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
  {n d m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {α : Type} [Fintype α] {N δ t Z H T : ℝ}

structure Narrow (a : RowLabel) (δ : ℝ) : Prop where
  size : a.r ≤ δ
  small : δ ≤ 1/8
  low : 0 ≤ a.v
  high : a.v ≤ a.r/8

namespace Narrow

variable {a : RowLabel} (h : Narrow a δ) (ht : t ∈ Icc (0:ℝ) 1)
include h ht

lemma distortion : 1 ≤ divisor a t ∧ divisor a t ≤ 1+δ := by
  have hr := a.positive
  have hv := h.low
  have htv : t*a.v ≤ a.r/8 := (mul_le_of_le_one_left hv ht.2).trans h.high
  have htr : t*a.r ≤ a.r := mul_le_of_le_one_left hr.le ht.2
  unfold divisor
  constructor
  · nlinarith [mul_nonneg ht.1 hv,sq_nonneg (t*a.r/2)]
  have h₁ := pow_le_pow_left₀ (mul_nonneg ht.1 hv) htv 2
  have h₂ := pow_le_pow_left₀ (mul_nonneg ht.1 hr.le) htr 2
  nlinarith [h.size,h.small]

lemma lengths : (1-δ)*a.r ≤ (moved a t).r ∧ (moved a t).r ≤ a.r := by
  change _ ≤ a.r/divisor a t ∧ a.r/divisor a t ≤ _
  obtain ⟨h₁,h₂⟩ := h.distortion ht
  have hr := a.positive
  refine ⟨(le_div_iff₀ (divisor_pos _ _)).mpr ?_,div_le_self hr.le h₁⟩
  have he : (1-δ)*divisor a t ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 1-δ by linarith [h.small])]
  linarith only [mul_le_mul_of_nonneg_right he hr.le]

lemma rapidity : |(moved a t).v| ≤ a.r/2 := by
  have hv := h.low
  have hr := a.positive
  have ht₀ := ht.1
  change |(a.v+t*(a.v^2+a.r^2/4))/divisor a t| ≤ _
  rw [abs_div,abs_of_pos (divisor_pos _ _),abs_of_nonneg (by positivity)]
  refine (div_le_self (by positivity) (h.distortion ht).1).trans ?_
  have hv' := pow_le_pow_left₀ hv h.high 2
  nlinarith [h.size,h.small,h.high,mul_le_of_le_one_left
    (show 0 ≤ a.v^2+a.r^2/4 by positivity) ht.2]

lemma rounded_width (hn : 0 < N) (hs : 1 ≤ δ*(N*a.r)) :
    let w := width N (moved a t)
    1 ≤ w ∧ (1-2*δ)*(N*a.r) ≤ w ∧ (w:ℝ) ≤ N*a.r ∧
      N*a.r/2 ≤ (w:ℝ) ∧ |N*(moved a t).v| ≤ w := by
  intro w
  obtain ⟨h₁,h₂⟩ := h.lengths ht
  have hw : (w:ℝ) ≤ N*(moved a t).r := Nat.floor_le
    (mul_nonneg hn.le (moved a t).positive.le)
  have hw' : N*(moved a t).r < (w:ℝ)+1 := Nat.lt_floor_add_one _
  have hr := mul_pos hn a.positive
  have h₃ : (1-2*δ)*(N*a.r) ≤ w := by
    linarith only [hw',hs,mul_le_mul_of_nonneg_left h₁ hn.le]
  have h₄ : δ*(N*a.r) ≤ 1/8*(N*a.r) := mul_le_mul_of_nonneg_right h.small hr.le
  have h₅ : N*a.r/2 ≤ w := by linarith only [h₃,h₄,hr]
  refine ⟨?_,h₃,hw.trans (mul_le_mul_of_nonneg_left h₂ hn.le),h₅,?_⟩
  · exact_mod_cast (show (1:ℝ) ≤ w by linarith)
  rw [abs_mul,abs_of_pos hn]
  linarith only [mul_le_mul_of_nonneg_left (h.rapidity ht) hn.le,h₅]

lemma rounded_variance (hn : 0 < N) (hs : 1 ≤ δ*(N*a.r)) (d : ℕ) :
    let w := width N (moved a t)
    |gam d w - (N*a.r)^2 / (d+1:ℝ)| ≤
      ((d:ℝ)+4)*δ*((N*a.r)^2/(d+1:ℝ)) := by
  intro w
  obtain ⟨_,h₁,h₂,h₃,_⟩ := h.rounded_width ht hn hs
  have hr := mul_pos hn a.positive
  have hp := a.positive.trans_le h.size
  have hd : 0 < (d:ℝ)+1 := by positivity
  have hw : 0 ≤ (w:ℝ) := Nat.cast_nonneg _
  have h₄ : (N*a.r)^2 - (w:ℝ)^2 ≤ 4*δ*(N*a.r)^2 := by
    have h₅ : N*a.r-(w:ℝ) ≤ 2*δ*(N*a.r) := by linarith only [h₁]
    have h₆ : N*a.r+(w:ℝ) ≤ 2*(N*a.r) := by linarith only [h₂]
    linarith only [mul_le_mul h₅ h₆ (by positivity) (by positivity)]
  unfold gam
  rw [←sub_div,abs_div,abs_of_pos hd,←mul_div_assoc,div_le_div_iff_of_pos_right hd,abs_le]
  have hu : (w:ℝ) ≤ δ*(N*a.r)^2 := by linarith only [h₂,mul_le_mul_of_nonneg_right hs hr.le]
  constructor
  · linarith only [h₄,mul_nonneg hw (Nat.cast_nonneg (α := ℝ) d),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (show 0 ≤ δ*(N*a.r)^2 by positivity)]
  linarith only [pow_le_pow_left₀ hw h₂ 2,mul_le_mul_of_nonneg_left hu
    (Nat.cast_nonneg (α := ℝ) d),show 0 ≤ δ*(N*a.r)^2 by positivity]

end Narrow
end Kpz.Profile.Gauge
