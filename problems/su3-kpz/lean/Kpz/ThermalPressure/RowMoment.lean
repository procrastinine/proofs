import Kpz.ThermalPressure.RowSine

/-!
# A dyadic first moment estimate from the sine tests
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut
open scoped Topology BigOperators

open Metric Set
open scoped ComplexConjugate

namespace Kpz.ThermalPressure

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {F : Ω → ℂ → ℂ} {t T B K L : ℝ} {z : ℂ}




namespace SineTest
variable {f : Ω → ℝ} {δ r : ℝ}

def packet (δ : ℝ) (j : ℕ) (x : ℝ) :=
  (π^2/4*(δ*2^j)) * (1-cos ((δ*2^j)⁻¹*x))

lemma majorant (hd : 0 < δ) (m : ℕ) (x : ℝ) :
    |x| ≤ δ + x^2/(δ*2^m) + ∑ j ∈ Finset.range m, packet δ j x := by
  have h : ∀ n : ℕ, |x| ≤ δ + piece (δ*2^n) x + ∑ j ∈ Finset.range n, packet δ j x := by
    intro n
    induction n with
    | zero => simpa using small hd x
    | succ n ih =>
      rw [Finset.sum_range_succ,pow_succ,←mul_assoc]
      have hs : piece (δ*2^n) x ≤ piece (δ*2^n*2) x + packet δ n x := step (by positivity) x
      linarith
  exact (h m).trans (add_le_add (add_le_add le_rfl (min_le_right _ _)) le_rfl)

lemma packet_cost (hf : Measurable f) (hi : Integrable f μ) (hd : 0 < δ)
    (hh : ∀ t ∈ Icc (0:ℝ) δ⁻¹, |∫ w, (probe hf t).z w * f w ∂μ| ≤ B) (j : ℕ) :
    Integrable (fun w => packet δ j (f w)) μ ∧
    (∫ w, packet δ j (f w) ∂μ) ≤ π^2/4*B := by
  have ht : (δ*2^j)⁻¹ ∈ Icc (0:ℝ) δ⁻¹ :=
    ⟨by positivity,inv_anti₀ hd (le_mul_of_one_le_right hd.le
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)))⟩
  refine ⟨(integrable μ hf _).const_mul _,?_⟩
  simp_rw [packet,integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (control hf hi hh ht)
    (by positivity : 0 ≤ π^2/4*(δ*2^j))).trans_eq (by field_simp)

/-- Only bounded frequencies up to the reciprocal target resolution are
tested. A second moment controls the distant tail. -/
theorem moment (hf : Measurable f) (hi : Integrable f μ)
    (hs : Integrable (fun w => f w ^ 2) μ) (hd : 0 < δ) (m : ℕ)
    (hh : ∀ t ∈ Icc (0:ℝ) δ⁻¹, |∫ w, (probe hf t).z w * f w ∂μ| ≤ B) :
    (∫ w, |f w| ∂μ) ≤ μ.real univ * δ +
      (∫ w, f w ^ 2 ∂μ)/(δ*2^m) + m*(π^2/4*B) := by
  have ha := integrable_finsetSum (Finset.range m) (fun j _ => (packet_cost hf hi hd hh j).1)
  have hb := hs.div_const (δ*2^m)
  have hc := (integrable_const (μ:=μ) δ).add hb
  refine (integral_mono hi.abs (hc.add ha) (fun w => majorant hd m (f w))).trans ?_
  rw [integral_add' hc ha,integral_add' (integrable_const _) hb,integral_const,smul_eq_mul,
    integral_div,integral_finsetSum _ fun j _ => (packet_cost hf hi hd hh j).1]
  refine add_le_add le_rfl ((Finset.sum_le_sum fun j _ =>
    (packet_cost hf hi hd hh j).2).trans_eq ?_)
  simp

end SineTest

end Kpz.ThermalPressure
