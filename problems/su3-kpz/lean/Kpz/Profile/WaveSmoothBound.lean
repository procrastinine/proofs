import Kpz.Profile.WaveSmoothKernel
import Kpz.Profile.WaveSmoothSplit
import Kpz.Profile.WaveSmoothTest

/-!
# Integrating a family of local error estimates

Inside the window the density itself is a valid test after division
by a fixed constant. Outside, a quadratic moment bounds the integral
for every horizontal displacement of the kernel.
-/

noncomputable section

open Filter Topology Set MeasureTheory Real

namespace Kpz.Profile.Cut.Smear

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {w : Ω → ℝ → ℂ} {Z : Ω → ℂ} {g f : ℝ → ℝ} {L E a b x t : ℝ}


variable {M : ℕ}

theorem integrated_error (hm : Measurable (Function.uncurry w)) (hw : ∀ z u, ‖w z u‖ ≤ 2)
    (hM : 0 < (M:ℝ)) (ht : 1/2 ≤ t) (ht' : t ≤ 1) (hE : 0 < E)
    (hi : ∀ (a b : ℝ) (F : ℝ → ℂ), -(M:ℝ) ≤ a → b ≤ M → b-a ≤ 1 →
      Measurable F → (∀ u ∈ Icc a b, ‖F u‖ ≤ 1) →
      (∫ z, ‖∫ u in Icc a b, F u*w z u‖^2 ∂μ) ≤ E^2)
    (j : Fin 2) (x : ℝ) (hz : Measurable Z) (hZ : ∀ z, ‖Z z‖ ≤ 1) :
    let g := fun u => Jet.Strip.density j t (u-x) * (∫ z, (Z z*w z u).im ∂μ)
    Integrable g ∧ |∫ u, g u| ≤
      2*(M:ℝ)*(envelope*E)+(M:ℝ)⁻¹^2*(16*π*envelope*(1+x^2)) := by
  intro g
  have h₀ : Measurable (fun u => Jet.Strip.density j t (u-x)) :=
    (Jet.Strip.density_cont j t).measurable.comp (measurable_id.sub_const x)
  have h₁ : Measurable (fun p : Ω × ℝ => (Z p.1 * w p.1 p.2).im) :=
    ((hz.comp measurable_fst).mul hm).im
  have hg : Measurable g := h₀.mul h₁.stronglyMeasurable.integral_prod_left'.measurable
  have h₂ (a b : ℝ) (ha : -(M:ℝ) ≤ a) (hb : b ≤ M) (hab : b-a ≤ 1) :
      |∫ u in Icc a b, g u| ≤ envelope*E :=
    test_local hm hw hz hZ h₀ envelope_pos hE (fun _ => density_bound j ht ht' _)
      (fun F => hi a b F ha hb hab)
  obtain ⟨hint,hb⟩ := majorant_integral x
  obtain ⟨hgi,hb'⟩ := window_and_tail hM hg hint
    (fun u => majorizes j ht ht' u x (test_mean hw hZ u)) h₂
  exact ⟨hgi,hb'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (sq_nonneg _)))⟩

end Kpz.Profile.Cut.Smear
