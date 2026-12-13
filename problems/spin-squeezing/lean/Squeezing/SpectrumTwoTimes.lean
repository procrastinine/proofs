module

public import Squeezing.SpectrumEchoChange

@[expose] public section

/-!
# Two specified phase comparisons characterize the full line
-/

noncomputable section
namespace Squeezing.RotationSpectrum
open Filter
open scoped Topology

open Real

variable {s : ℕ → Law}

def Vanishes (s : ℕ → Law) (u : ℝ) :=
  Tendsto (fun n => (s n).echo u) atTop (𝓝 0)

theorem Line.comparisons (h : Line s) (u : ℝ) : Vanishes s u := by
  have hl : Tendsto (fun n => (u^2+4)*(s n).error) atTop (𝓝 0) := by
    simpa only [mul_zero] using (show Tendsto (fun n => (s n).error) _ _ from h).const_mul
      (u^2+4)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun n => (s n).echo_nonneg _) (fun n => (s n).echo_upper _)

theorem Control.two (h : Control s)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, (s n).axial ≤ C) :
    Line s ↔ Vanishes s (2*π) ∧ Vanishes s (2*π*√2) := by
  refine ⟨fun hh => ⟨hh.comparisons _,hh.comparisons _⟩,?_⟩
  rintro ⟨h₁,h₂⟩
  obtain ⟨A,ha,hA⟩ := h.mass
  obtain ⟨B,hb₀,hB⟩ := h.total
  obtain ⟨C,hc,hC⟩ := hb
  unfold Vanishes at h₁ h₂
  have ht := (((h₁.add h₂).const_mul (128*(A+B+C))).sqrt)
  rw [zero_add,mul_zero,Real.sqrt_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ht (Eventually.of_forall fun n => (s n).error_nonneg) ?_
  filter_upwards [hA,hB,hC] with n hm hn hv
  apply Real.le_sqrt_of_sq_le
  apply (s n).two_echo.trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hm hn) hv) (by norm_num))
    (add_nonneg ((s n).echo_nonneg _) ((s n).echo_nonneg _))

namespace Sample

variable {d : Scale} {β r : ℝ} (a : Sample d β r)

def test (n : ℕ) (u : ℝ) :=
  (a.m n).echo (a.m n).A β (u*(β/(r*d.step n))) (u*d.step n)

theorem test_iff (b : ∀ n, (a.m n).Frame) (u : ℝ) :
    Vanishes (fun n => (a.spectrum b n).law) u ↔
    Tendsto (fun n => a.test n u) atTop (𝓝 0) := by
  have he : (fun n => (a.spectrum b n).law.echo u) = fun n => r*a.test n u :=
    funext fun n => (b n).echo_eq a.temp a.ratio (d.pos n) u
  unfold Vanishes
  rw [he]
  constructor
  · intro h
    simpa only [mul_div_cancel_left₀ _ a.ratio.ne',zero_div] using h.div_const r
  intro h
  simpa only [mul_zero] using h.const_mul r

theorem axial_bound (h : Static a) (b : ∀ n, (a.m n).Frame)
    {C : ℝ} (hc : ∀ n, ‖(a.m n).A‖ ≤ C) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ n in atTop, (a.spectrum b n).law.axial ≤ L := by
  refine ⟨C^2*2,by positivity,?_⟩
  filter_upwards [(a.ordered h b).variance.eventually_lt_const one_lt_two] with n hv
  apply ((b n).axial a.temp a.ratio (d.pos n)).trans
  exact (mul_le_mul_of_nonneg_left hv.le (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc n) 2) (by norm_num))

theorem test_line (h : Static a) (b : ∀ n, (a.m n).Frame)
    {C : ℝ} (hc : ∀ n, ‖(a.m n).A‖ ≤ C) :
    Line (fun n => (a.spectrum b n).law) ↔
      Tendsto (fun n => a.test n (2*π)) atTop (𝓝 0) ∧
      Tendsto (fun n => a.test n (2*π*√2)) atTop (𝓝 0) := by
  rw [(a.ordered h b).control.two (a.axial_bound h b hc),a.test_iff b,a.test_iff b]

end Sample

end Squeezing.RotationSpectrum
