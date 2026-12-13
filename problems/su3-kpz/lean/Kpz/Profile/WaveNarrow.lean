import Kpz.Profile.WaveCoordinates
import Kpz.Profile.WaveDamping

/-!
# A rapidity cutoff for the temporal phase

The full-width approximation controls the energy of the cosine.
The narrower approximation and its rapidity tail control the
localization error. Here both use a single spectral representation.
-/
noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Kpz.LaxFamily Scatter Scatter.RectangleModule

variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ}


open Scatter.Cell
open scoped NNReal

variable {C : Cutoff} {B M N U x t L k α ε H : ℝ}

namespace JointRows

variable {J : JointRows hS q Q κ}

variable [IsMarkovKernel κ]

theorem wide_energy (hk : J.Good k) (hb : UniformBounds C d B)
    (hc : Constants d B L H) (hn : 4 ≤ N) :
    Integrable (fun z => (N^3*J.band C 1 N (k,z))^2) (κ k) ∧
    (∫ z, (N^3*J.band C 1 N (k,z))^2 ∂κ k) ≤ H * Dk k^2 * N^4 := by
  have hp := positive_scale hn
  obtain ⟨hi,he⟩ := J.band_second hk hb hn 1
  simp only [Fin.val_one,pow_one] at he
  simp only [mul_pow]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (N^3)^2)).trans
  calc
    _ = (densityConstant d B * windowConstant d)^2 * Dk k^2 * N^4 := by field_simp
    _ ≤ _ := by gcongr; exact hc.square

private lemma powers (hn : 0 < N) (α : ℝ) :
    N^3*N^(1-α) = N^(4-α) ∧
    (N^3)^2 * ((N^(1-α))^2 / (N^(1-α/3))^3)^2 = N^(4-2*α) := by
  constructor
  · rw [← Real.rpow_natCast,← Real.rpow_add hn]
    congr 1
    norm_num
    ring
  rw [← Real.rpow_natCast N 3,← Real.rpow_mul_natCast hn.le,← Real.rpow_mul_natCast hn.le,
    ← Real.rpow_mul_natCast hn.le,← Real.rpow_sub hn,← Real.rpow_mul_natCast hn.le,← Real.rpow_add hn]
  congr 1
  push_cast
  ring

theorem tail_energy (hk : J.Good k) (hb : UniformBounds C d B)
    (hc : Constants d B L H) (hm : 4 ≤ N^(1-α)) (hn : 1 ≤ N) :
    let M := N^(1-α)
    let U := N^(1-α/3)
    Integrable (fun z => (N^3*J.band C 1 M (k,z) - N^3*J.truncated C 1 M U (k,z))^2) (κ k) ∧
    (∫ z, (N^3*J.band C 1 M (k,z) - N^3*J.truncated C 1 M U (k,z))^2 ∂κ k) ≤
      H * Dk k^2 * N^(4-2*α) := by
  have hp := zero_lt_one.trans_le hn
  obtain ⟨hi,he⟩ := J.tail_second hk hb hm
    (by positivity : 0 < N^(1-α/3))
  simp only [← mul_sub,mul_pow]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (N^3)^2)).trans
  calc
    _ = (densityConstant d B * windowConstant d)^2 * Dk k^2 * N^(4-2*α) := by
      rw [← (powers hp α).2]
      ring
    _ ≤ _ := by gcongr; exact hc.square

variable {X : Type*} [MeasurableSpace X]

def narrow (J : JointRows hS q Q κ) (w : SignedDistribution X d α H N) :=
  J.field Set.univ w.i w.v

omit [IsMarkovKernel κ] in
lemma narrow_measurable (J : JointRows hS q Q κ) (w : SignedDistribution X d α H N) :
    Measurable (Function.uncurry (J.narrow w)) :=
  J.field_measurable MeasurableSet.univ w.index w.rapidity

omit [IsMarkovKernel κ] in
lemma narrow_unit (J : JointRows hS q Q κ) (w : SignedDistribution X d α H N) :
    ∀ p x, ‖J.narrow w p x‖ = 1 := J.field_unit _ _ _

omit [IsMarkovKernel κ] in
lemma narrow_phase (J : JointRows hS q Q κ) (w : SignedDistribution X d α H N)
    (hb : UniformBounds C d B) (hm : 4 ≤ N^(1-α)) (hs : SamplesFrequency w C)
    (p : ℝ × Ω) :
    poissonPhase w.r w.ν (J.narrow w p) =
      N^3 * J.truncated C 1 (N^(1-α)) (N^(1-α/3)) p := by
  have h := J.combined_phase hb hm MeasurableSet.univ w.index w.rapidity
    (measurableSet_Icc (a := -(N^(1-α/3))) (b := N^(1-α/3)))
    (r := w.r) (ν := w.ν) (x := 0) (t := 1) (N := N)
    (by simp only [Set.indicator_univ]; exact hs) p
  simp only [zero_mul,zero_add,one_mul] at h
  exact h

omit [IsMarkovKernel κ] in
lemma narrow_loss (J : JointRows hS q Q κ) (w : SignedDistribution X d α H N)
    (hb : UniformBounds C d B) (hm : 4 ≤ N^(1-α)) (hn : 1 ≤ N)
    (hs : SamplesFrequency w C) (p : ℝ × Ω) :
    poissonLoss w.r w.ν (J.narrow w p) ≤
      |(0:ℝ)| * N^2 * J.damping C 0 (N^(1-α)) p +
      |(1:ℝ)| * N^3 * J.damping C 1 (N^(1-α)) p :=
  J.combined_loss hb hm (zero_le_one.trans hn) MeasurableSet.univ w.index w.rapidity
    (measurableSet_Icc (a := -(N^(1-α/3))) (b := N^(1-α/3)))
    (by simp only [Set.indicator_univ]; exact hs) p

theorem truncation (hk : J.Regular k)
    (hb : UniformBounds C d B) (hc : Constants d B L H)
    (hm : 4 ≤ N^(1-α)) (hn : 4 ≤ N) (hl : 1 ≤ log (2*N))
    (h₁ : J.Derivative C L (N^(1-α)) N k) (h₂ : J.Derivative C L N N k)
    (w : SignedDistribution X d α H N) (hs : SamplesFrequency w C) :
    TruncationBounds q α H N k (κ k) (fun z => J.ω (k,z))
      (fun z => N^3*J.band C 1 N (k,z))
      (fun z => N^3*J.band C 1 (N^(1-α)) (k,z))
      (fun z => poissonPhase w.r w.ν (J.narrow w (k,z)))
      (fun z => poissonLoss w.r w.ν (J.narrow w (k,z))) := by
  have hn' : 1 ≤ N := by linarith
  obtain ⟨hf,hf'⟩ := h₁.scaled_time hb hc hk hm hn' hl
  obtain ⟨hg,hg'⟩ := h₂.scaled_time hb hc hk hn hn' hl
  obtain ⟨hd,hd'⟩ := wide_energy hk.1 hb hc hn
  obtain ⟨ht,ht'⟩ := tail_energy hk.1 hb hc hm hn'
  obtain ⟨he,he'⟩ := poisson_control hk.1 hb hc hm hn'
    (J.narrow_measurable w) (J.narrow_unit w) (J.narrow_loss w hb hm hn' hs)
  have hN := (powers (positive_scale hn) α).1
  rw [hN] at hf'
  rw [show N^3*N = N^4 by ring] at hg'
  simp only [abs_zero,zero_mul,zero_add,abs_one,one_mul,hN] at he'
  simp only [J.narrow_phase w hb hm hs]
  exact ⟨J.frequency.comp measurable_prodMk_left,hk.2.1,hf,hf',hg,hg',hd,hd',ht,ht',he,he'⟩

end JointRows

end Kpz.Profile.Cut
