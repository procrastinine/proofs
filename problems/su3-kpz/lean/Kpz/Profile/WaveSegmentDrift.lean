import Kpz.Profile.WaveSegmentFinite

/-!
# The limiting exponent of a product of short lines
-/

noncomputable section

open Matrix Real MeasureTheory Filter Kpz.Profile.Scatter
open scoped Topology Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne


open Square Square.Rotation Groups


namespace Rail


open Square.Disk

variable {n : ℕ} [NeZero n] {σ : ℕ → Type}
  {s : ∀ i, σ i → RowLabel} {L : ∀ i, List (σ i)} {p b C : ℝ}

def rate (j : Fin n) (p : ℝ) (z : ℂ) :=
  p * rankSlope j * z.im^2 + p^2 * (2*z.im^2/n)

set_option maxHeartbeats 500000 in
omit [NeZero n] in
lemma exponent_window (j : Fin n) (p : ℝ) (z : ℂ) (hc : rate j p z < C) :
    ∀ᶠ a : ℝ × ℝ in 𝓝 (0,0),
      (|p| *(4*(Square.Disk.angle a.1 a.2 z).re^2+|(Square.Disk.angle a.1 a.2 z).re|) ≤ 1) ∧
      exponent j p (direction a.1 a.2 z).re a.2 ≤ C := by
  have ha : ContinuousAt (fun a : ℝ × ℝ => direction a.1 a.2 z) (0,0) :=
    (direction_continuous z).comp
      (f := fun a : ℝ × ℝ => (a,z)) (continuous_id.prodMk continuous_const).continuousAt
  have hC : Continuous (fun u : ℝ × ℝ => exponent j p u.1 u.2) := by
    unfold exponent
    fun_prop
  have hr : ContinuousAt (fun a : ℝ × ℝ => (direction a.1 a.2 z).re) (0,0) :=
    Complex.continuous_re.continuousAt.comp ha
  have hf : ContinuousAt (fun a : ℝ × ℝ => exponent j p (direction a.1 a.2 z).re a.2) (0,0) :=
    hC.continuousAt.comp (f := fun a : ℝ × ℝ => ((direction a.1 a.2 z).re,a.2))
      (hr.prodMk continuousAt_snd)
  have hh : Continuous (fun y : ℝ => |p| *(4*y^2+|y|)) := by fun_prop
  have hx : ContinuousAt (fun a : ℝ × ℝ => a.2*(direction a.1 a.2 z).re) (0,0) :=
    continuousAt_snd.mul hr
  have he : exponent j p (direction 0 0 z).re 0 = rate j p z := by
    rw [direction_zero,Complex.mul_re,Complex.I_re,Complex.I_im,exponent,rate]
    simp
    ring
  have h₁ := hf.tendsto.eventually (gt_mem_nhds (show exponent j p (direction 0 0 z).re 0 < C by
    rwa [he]))
  have h₂ : ∀ᶠ a : ℝ × ℝ in 𝓝 (0,0),
      |p| *(4*(a.2*(direction a.1 a.2 z).re)^2+|a.2*(direction a.1 a.2 z).re|) < 1 := by
    have hm : ContinuousAt (fun a : ℝ × ℝ => |p| *(4*(a.2*(direction a.1 a.2 z).re)^2+|a.2*(direction a.1 a.2 z).re|)) (0,0) := hh.continuousAt.comp hx
    exact hm.tendsto.eventually (gt_mem_nhds (by simp))
  filter_upwards [h₁,h₂] with a h₁ h₂
  rw [← exact_angle,Complex.re_ofReal_mul]
  exact ⟨h₂.le,le_of_lt h₁⟩

theorem Shrinks.moment [∀ i, Fintype (σ i)] (h : Shrinks s b L) (hn : 1 < n)
    (j : Fin n) (U : Rotation.Group n) (z : ℂ) (hp : 0 ≤ p) (hc : rate j p z < C)
    (hl : ∀ i, (L i).Nodup) :
    ∀ᶠ i in atTop,
      let f := fun a : σ i → Line n => exp (p * growth U j (path (s i) b (L i) a z))
      Integrable f (ArrayLaw n (σ i)) ∧
      (∫ a, f a ∂ArrayLaw n (σ i)) ≤ exp (C*duration n (s i) (L i)) := by
  filter_upwards [h.local _ (exponent_window j p z hc)] with i hi
  exact path_bound hn j U hp (hl i) (fun a ha => (hi a ha).1) (fun a ha => (hi a ha).2)

end Rail

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
