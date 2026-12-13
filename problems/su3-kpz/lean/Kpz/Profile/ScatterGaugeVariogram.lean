import Kpz.Profile.ScatterSpectralComparison

/-!
# A spectral formula for the squared distance between cuts

The same denominator occurs for every cut in a word. Polarization
therefore gives the squared distance directly in terms of the two
products of phases.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Matrix MeasureTheory ProbabilityTheory Kpz.Rows.Gate Kpz.LaxFamily Kpz.Fibre Kpz.Transport
open scoped ComplexConjugate ProbabilityTheory
namespace Kpz.Profile.Gauge
open Scatter Cut

variable {n d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
  {ι : Type} [Fintype ι] [DecidableEq ι] {l : ι → RowLabel}
  {A B L M X Y C Z : List ι} {N R : ℝ}

def cutDensity (F G : ℝ × Ω → ℂ) (p : ℝ × Ω) :=
  ‖F p - G p‖^2 / Dk p.1^2

def cutVariance (N : ℝ) (κ : Kernel ℝ Ω) (F G : ℝ × Ω → ℂ) :=
  (∫ p, cutDensity F G p ∂brillouin ⊗ₘ κ) / N^2

lemma cutDensity_eq (F G : ℝ × Ω → ℂ) (p : ℝ × Ω) :
    cutDensity F G p = (spectralPair F F p).re + (spectralPair G G p).re -
      2*(spectralPair F G p).re := by
  rw [spectralPair_re,spectralPair_re,spectralPair_re,← mul_div_assoc,← add_div,← sub_div,
    cutDensity]
  congr 1
  have h : ‖F p - G p‖ = ‖(1-F p)-(1-G p)‖ := by
    rw [sub_sub_sub_cancel_left,norm_sub_rev]
  rw [h,Complex.sq_norm,Complex.normSq_sub]
  rw [mul_comm (conj (1-F p)),mul_comm (conj (1-G p)),Complex.mul_conj,
    Complex.mul_conj,Complex.ofReal_re,Complex.ofReal_re]
  simp [Complex.mul_re]

lemma cutVariance_eq {F G : ℝ × Ω → ℂ}
    (hf : Integrable (spectralPair F F) (brillouin ⊗ₘ κ))
    (hg : Integrable (spectralPair G G) (brillouin ⊗ₘ κ))
    (hm : Integrable (spectralPair F G) (brillouin ⊗ₘ κ)) (N : ℝ) :
    Integrable (cutDensity F G) (brillouin ⊗ₘ κ) ∧
    cutVariance N κ F G =
      cutOverlap N κ F F + cutOverlap N κ G G - 2 * cutOverlap N κ F G := by
  have h := (hf.re.add hg.re).sub (hm.re.const_mul 2)
  constructor
  · exact h.congr (.of_forall fun p => (cutDensity_eq F G p).symm)
  unfold cutVariance cutOverlap
  simp only [cutDensity_eq,← spectralPair_re]
  have h₁ : Integrable (fun p => (spectralPair F F p).re) (brillouin ⊗ₘ κ) := hf.re
  have h₂ : Integrable (fun p => (spectralPair G G p).re) (brillouin ⊗ₘ κ) := hg.re
  have h₃ : Integrable (fun p => (spectralPair F G p).re) (brillouin ⊗ₘ κ) := hm.re
  rw [integral_sub (f := fun p => (spectralPair F F p).re + (spectralPair G G p).re)
    (h₁.add h₂) (h₃.const_mul 2),integral_add h₁ h₂,
    integral_const_mul]
  ring

lemma list_variance (J : JointRows hS q Q κ) (a : ι → Fin (d-1))
    (hw : ∀ i, 1 ≤ N*(l i).r) (hn : 0 < N) (hl : (X ++ Y).Nodup) :
    let F := J.listFactor a l N
    let ha := fun i => (Cell.height_lt (a i)).le
    let U := blockUnitary (exteriorGates ha l N) X Y
    let H := fun W => (N:ℂ)⁻¹ • exteriorCharge ha l N Q W
    Integrable (cutDensity (F X) (F Y)) (brillouin ⊗ₘ κ) ∧
    cutVariance N κ (F X) (F Y) = 2 * traceCost U (H X) (H Y) := by
  intro F ha U H
  have ha₁ : ∀ i, 1 ≤ Cell.height (a i) := fun i => Cell.height_pos (a i)
  have hx := physical_boundary S hS ha ha₁ l N J.hermitian J.traceless hl.of_append_left
  have hy := physical_boundary S hS ha ha₁ l N J.hermitian J.traceless hl.of_append_right
  have fx := J.listFactor_diagonal a l hw X
  have fy := J.listFactor_diagonal a l hw Y
  obtain ⟨hi,he⟩ := cutVariance_eq (hx.pair_integrable fx hx fx)
    (hy.pair_integrable fy hy fy) (hx.pair_integrable fx hy fy) N
  refine ⟨hi,?_⟩
  unfold F H U
  rw [he,hx.overlap fx hx fx,hy.overlap fy hy fy,hx.overlap fx hy fy,
    hx.self,hy.self,physical_mixed S hS ha ha₁ l N J.hermitian J.traceless hn hl,
    traceCost,scale_self,scale_self,scale_mixed]
  ring

end Kpz.Profile.Gauge
