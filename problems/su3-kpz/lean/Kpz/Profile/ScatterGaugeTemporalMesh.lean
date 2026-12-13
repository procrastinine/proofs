import Kpz.Profile.ScatterGaugeTemporalGrid

/-!
# Error of the time density on the width mesh

The difference of the two densities gains a factor 1/M while
retaining five powers of rapidity decay. In particular, two powers
remain available for the conditional mean-square estimate.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge.Shear
open Scatter Scatter.Cell Cut Contact Contact.Scales Optical

variable {d n m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η N M T u x t k s B : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
  {C : Cutoff} {a : Fin (d-1)} {p : Place}
  {e : Fin m → ℝ} {i : Fin m}

def unitWeight (C : Cutoff) (d : ℕ) (p : Place) := shape C d p.1 p.2

lemma shape_zero (h : unitWeight C d p ≠ 0) : p ∈ zone := core_zone (support h)

lemma unit_integrable (C : Cutoff) (d : ℕ) [NeZero d] :
    IntegrableOn (unitWeight C d) upper := by
  obtain ⟨B,hB,h⟩ := unit_envelope C d
  refine integrable_of_bound (shape_measurable C d) (zero_le_one.trans hB)
    (fun _ _ hp => shape_zero hp) (fun p _ _ => (h p).trans ?_)
  rw [tail,←mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by simp) (by decide))

lemma grid_integrable (hb : UniformBounds C d B) (a : Fin (d-1)) (hM : 4 ≤ M) :
    IntegrableOn (gridWeight C a M) upper := by
  have hB := hb.one
  refine integrable_of_bound (measurable_scaledWeight C d (height a) 1 1 M)
    (by positivity : 0 ≤ 2*B) (fun _ _ hp => grid_zone hM hp) (fun p _ _ => ?_)
  refine ((hb.bound a 1).scaled_bound zero_lt_one (by linarith : 0 < M)
    (by linarith) p.1 p.2).trans ?_
  rw [tail,←mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by simp) (by decide))

lemma time_loss (a : Fin (d-1)) (hp : p ∈ zone) (hM : 8 ≤ M) (hd : (d:ℝ) ≤ M) (k : ℝ) :
    rawLoss k (timeMark a M p) ≤ 72*d*M^4*(1+|p.2|)^2*Dk k^2 := by
  let t := timeMark a M p
  have ht : ((t.1.2+1:ℕ):ℝ) ≤ 4*M := by
    simp only [t,timeMark,Nat.sub_add_cancel (width_range hp hM).1]
    exact (width_range hp hM).2.2
  change (d:ℝ)/2*((t.1.2+1:ℕ):ℝ)^2*markDenom t*Dk k^2 ≤ _
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) ht 2) (by positivity)) (temporal_denom a hp hM hd)
    (zero_le_one.trans (mark_denom_ge _)) (by positivity)) (sq_nonneg _)).trans_eq ?_
  ring

def meshCoef (C : Cutoff) (a : Fin (d-1)) (M t : ℝ) (p : Place) :=
  t*(gridWeight C a M p-unitWeight C d p)*(1+|p.2|)^2

lemma mesh_measurable (C : Cutoff) (a : Fin (d-1)) (M t : ℝ) :
    Measurable (meshCoef C a M t) :=
  (((measurable_scaledWeight C d (height a) 1 1 M).sub
    (shape_measurable C d)).const_mul _).mul (by fun_prop)

lemma mesh_bound (hb : UniformBounds C d B) (a : Fin (d-1))
    (hM : 4 ≤ M) (t : ℝ) (p : Place) :
    |meshCoef C a M t p| *(1+|p.2|) ≤ |t| *(4*B/M) := by
  have hm : 0 < M := by linarith
  have h : |gridWeight C a M p-unitWeight C d p| ≤ 4*B/M/(1+|p.2|)^5 := by
    simpa only [one_mul,Fin.val_one] using!
      (hb.bound a 1).scaled_error NeZero.one_le (Cell.height_pos _) zero_lt_one hm
        (by linarith) p.1 p.2
  have hB := hb.one
  rw [meshCoef,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (1+|p.2|))]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (abs_nonneg _)) (sq_nonneg _)) (by positivity)).trans ?_
  have hy : 1 ≤ (1+|p.2|)^2 := one_le_pow₀ (by simp)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hy (show 0 ≤ |t| *B by positivity)]

end Kpz.Profile.Gauge.Shear
