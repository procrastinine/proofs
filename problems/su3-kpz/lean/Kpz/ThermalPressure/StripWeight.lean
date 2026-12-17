import Kpz.ThermalPressure.StripRecover

/-!
# Uniform first moments for thermal weights and their incoming sums
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


open Jet ThermalHierarchy
open ThermalState.Fusion (realPart)

variable {F P : Family d} {J : ℂ} {q r : ℕ}

/-- A signed row of order two with four powers of rapidity decay pairs
uniformly in the row with any linearly growing function. -/
lemma AxisBound.linear_moment (h : AxisBound 2 q F) (hf : SmoothAxis F) (hq : 4 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      Integrable (fun x => realPart F i x * (1+|x|)) ∧ linearMass (realPart F i) ≤ C := by
  obtain ⟨A,hA,ha⟩ := h
  refine ⟨A*π,by positivity,fun i => ?_⟩
  have hw := width_pos i
  have hx (x : ℝ) :
      |realPart F i x| * (1+|x|) ≤ A * width i * (1/(width i + |x|)^2) := by
    have huo : 1+|x| ≤ scale i x := by simpa [scale] using add_le_add_left (width_one i) |x|
    have hu : 0 < scale i x := zero_lt_one.trans_le (scale_one i x)
    have hs : width i ≤ scale i x := by simp [scale]
    have hd : ‖F i x‖ ≤ A*width i^2 / scale i x^4 :=
      (ha _ _).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ (scale_one i x) hq))
    refine (mul_le_mul ((Complex.abs_re_le_norm _).trans hd) huo (by positivity)
      (by positivity)).trans ?_
    rw [←show scale i x = width i + |x| by simp [scale]]
    calc
      _ = (A*width i*(1/scale i x^2))*(width i/scale i x) := by field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hu).mpr hs)
  obtain ⟨hi,hi'⟩ := cauchy_kernel hw
  have hm := hi.const_mul (A*width i)
  have he : ∀ x : ℝ, ‖realPart F i x * (1+|x|)‖ = |realPart F i x| * (1+|x|) := by
    intro x
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < 1+|x| by positivity)]
  have hw' : Integrable (fun x => realPart F i x * (1+|x|)) := by
    apply Integrable.mono' hm
    · exact ((hf.real_continuous i).mul (by fun_prop)).aestronglyMeasurable
    · exact .of_forall fun x => (he x).trans_le (hx x)
  refine ⟨hw',?_⟩
  have hl : Integrable (fun x => |realPart F i x| * (1+|x|)) := by
    simpa only [he] using hw'.norm
  refine (integral_mono hl hm hx).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hi' (by positivity)).trans_eq (by field_simp)

lemma WeightLaw.normalized (h : WeightLaw P F r J) :
    AxisBound 2 (4+r) (normalizedWeight F r) ∧
    AxisBound 2 (6+r) (greenDrift P (normalizedWeight F r)) := by
  refine ⟨(h.expansion.jet_bound h.smooth r).smul _,?_⟩
  unfold normalizedWeight
  have he (a : ℂ) :
      greenDrift P (a • species F r) = a • greenDrift P (species F r) := by
    funext i u
    simp only [greenDrift,mul_smul_comm,hor,ver,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,Finset.mul_sum,mul_add,mul_sub]
    ring
  rw [he]
  exact h.drift.smul _

lemma AxisBound.weaken (h : AxisBound 2 q F) (hr : r ≤ q) :
    AxisBound 2 r F := by
  obtain ⟨C,hC,hc⟩ := h
  refine ⟨C,hC,fun i u => (hc i u).trans ?_⟩
  exact div_le_div_of_nonneg_left (mul_nonneg hC (sq_nonneg _))
    (pow_pos (zero_lt_one.trans_le (scale_one i u)) _)
    (pow_le_pow_right₀ (scale_one i u) hr)

lemma WeightLaw.incoming (h : WeightLaw P F r J) :
    AxisBound 2 (4+r) (hor (normalizedWeight F r - P*normalizedWeight F r) +
      ver (P*normalizedWeight F r)) := by
  have hg := (h.normalized.2.weaken (show 4+r ≤ 6+r by omega)).add (h.normalized.1.smul 2)
  simpa only [greenDrift,sub_add_cancel,sub_mul,one_mul] using hg

end Kpz.ThermalPressure
