import Kpz.ThermalPressure.BandMoment
import Kpz.Profile.WaveKernel

/-!
# The spin bound needed for a signed thermal multiplier
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


open Set
variable {M A E : ℝ} {r : ℕ} {f : RowIndex d × ℝ → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {g : Ω → RowIndex d × ℝ → ℝ}

namespace BandBound

omit [MeasurableSpace Ω] in
theorem supremum (h : BandBound M A r f) (hm : 2 ≤ M) (ha : 0 ≤ A)
    (hg : ∀ z x, |g z x| ≤ 1) (z : Ω) :
    |Cut.weighted (rowMeasure d) f g z| ≤ (3*d*π)*A / M^(2+r) := by
  obtain ⟨hi,he⟩ := h.mass hm ha
  rw [← Real.norm_eq_abs,Cut.weighted]
  refine (norm_integral_le_of_norm_le hi.abs (ae_of_all _ fun x => ?_)).trans he
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hg z x)

theorem second [IsFiniteMeasure μ] (h : BandBound M A r f) (hm : 2 ≤ M) (ha : 0 < A)
    (hg : Measurable (Function.uncurry g)) (hb : ∀ z x, |g z x| ≤ 1)
    (hs : ∀ᵐ x ∂rowMeasure d, (∫ z, g z x ^ 2 ∂μ) ≤
      E^2 * (width x.1 * (width x.1 + |x.2|))^2) :
    Integrable (fun z => Cut.weighted (rowMeasure d) f g z ^ 2) μ ∧
    (∫ z, Cut.weighted (rowMeasure d) f g z ^ 2 ∂μ) ≤
      (27*(d+1)*π*A*E/M^r)^2 := by
  have hm' : 0 < M := by linarith
  have hf := (h.mass hm ha.le).1
  have ht := h.moment hm ha.le (p:=1) (by omega)
  simp only [pow_one,show 2+r-1 = 1+r by omega] at ht
  have hc : 0 < (3*((d:ℝ)+1)*π)*A / M^(1+r) := by positivity
  have hw : (∫ x, |f x| * (M+|x.2|) ∂rowMeasure d) ≤ (3*((d:ℝ)+1)*π)*A / M^(1+r) :=
    ht.2.trans (by gcongr; linarith)
  have hh := weighted_second (ν:=rowMeasure d) (μ:=μ) (b:=f)
    (g:=g) (Y:=fun x => M+|x.2|) (A:=9*M*E)
    hf (measurable_const.add measurable_snd.abs)
    (fun x => (by linarith : 1 ≤ M).trans (le_add_of_nonneg_right (abs_nonneg x.2)))
    ht.1 hc hw hg hb (by
      filter_upwards [hs] with x hx
      intro hx'
      have he : width x.1 ∈ Icc (M-1) (2*M+1) := by
        by_contra hn
        exact hx' (h.support x hn)
      have hu : width x.1 ≤ 3*M := by linarith [he.2]
      have hs' : 0 < width x.1 := width_pos x.1
      refine hx.trans ?_
      calc
        _ ≤ E^2 * ((3*M)*(3*(M+|x.2|)))^2 := by
          have hu' : width x.1 + |x.2| ≤ 3*(M+|x.2|) := by linarith [abs_nonneg x.2]
          gcongr
        _ = _ := by ring)
  refine ⟨hh.1,hh.2.trans_eq ?_⟩
  rw [pow_add M,pow_one]
  field_simp
  ring

end BandBound

namespace WeightLaw
variable {F P : Family d} {j : Fin 2} {J : ℂ}

theorem sharp_envelope (h : WeightLaw P F j.val J) (C : Cutoff) (hd : 1 ≤ d) :
    ∃ D : ℝ, 0 < D ∧ ∀ M : ℝ, 4 ≤ M →
      BandBound M (D*(‖J‖+1/M)) j.val (bandDensity P F j.val C M) := by
  obtain ⟨B,hB⟩ := uniform_bounds C hd
  obtain ⟨A,hA,h₁⟩ := h.envelope C
  have hb := hB.one
  refine ⟨max A (2*B),lt_of_lt_of_le hA (le_max_left _ _),fun M hm => ?_⟩
  obtain ⟨hf,hg⟩ := h₁ M (by linarith)
  have hm' : 0 < M := by linarith
  refine ⟨hf.measurable,hf.support,fun z => ?_⟩
  let x := J * (Cut.density C j M z:ℂ)
  have h₂ := hg.decay z
  simp only [tracial_band j C (show 2 ≤ M by linarith)] at h₂
  change |bandDensity P F j.val C M z - x.re| ≤ _ at h₂
  have h₃ : |x.re| ≤ ‖J‖ * (2*B/(M+|z.2|)^(4+j.val)) := by
    refine (Complex.abs_re_le_norm _).trans ?_
    unfold x
    rw [norm_mul,
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (density_pointwise hB hm j z) (norm_nonneg _)
  have h₄ := sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans h₂)
  refine (h₄.trans (add_le_add le_rfl h₃)).trans ?_
  rw [← mul_div_assoc,← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [mul_add,mul_one_div,mul_comm _ ‖J‖,add_comm _ (_/M)]
  gcongr
  · exact le_max_left _ _
  · exact le_max_right _ _

end WeightLaw

end Kpz.ThermalPressure
