module

public import Kpz.Profile.WaveSquareCauchyMultiplier
public import Mathlib.Analysis.Complex.MeanValue

/-!
# Triangularity from the circle mean

An entire multiplier in z has no negative coefficients. Inversion
exchanges the two half-lines of coefficients of the symbol.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Circle

open Symbol

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

lemma mode_neg_point (i : ℤ) (x : Point) : mode i (-x) = mode (-i) x := by
  simp only [mode,fourier_apply,smul_neg,neg_smul]

lemma mode_pow (i : ℕ) (x : Point) : mode i x = (mode 1 x)^i := by
  induction i with
  | zero => simp [mode]
  | succ i hi =>
    rw [Nat.cast_succ,pow_succ,← hi]
    exact fourier_add

lemma average_mode (g : ℂ → ℂ) :
    (∫ x, g (mode 1 x) ∂law) = circleAverage g 0 1 := by
  have hp : 2*π ≠ (0:ℝ) := by positivity
  have h := intervalIntegral.integral_comp_div (a := 0) (b := 2*π)
    (fun t : ℝ => g (mode 1 (t:Point))) hp
  rw [zero_div,show 2*π/(2*π) = 0+1 by rw [div_self hp,zero_add],
    AddCircle.intervalIntegral_preimage 1 0 (fun x => g (mode 1 x))] at h
  rw [AddCircle.integral_haarAddCircle,inv_one,one_smul,circleAverage]
  rw [← inv_smul_smul₀ hp (∫ x, g (mode 1 x) ∂(volume : Measure Point)),← h]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  simp only [mode,fourier_coe_apply,circleMap]
  push_cast
  have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  congr 2
  field_simp
  rw [zero_add]

lemma vanishing_mode {g : ℂ → ℂ} (h : Differentiable ℂ g) {i : ℤ} (hi : 0 < i) :
    (∫ x, mode i x * g (mode 1 x) ∂law) = 0 := by
  have hp : i.toNat ≠ 0 := by omega
  have hm (x : Point) : mode i x = mode 1 x ^ i.toNat := by
    rw [← mode_pow,Int.toNat_of_nonneg hi.le]
  simp_rw [hm]
  have hd : Differentiable ℂ (fun z => z ^ i.toNat * g z) :=
    (differentiable_id.pow _).mul h
  rw [average_mode (fun z => z ^ i.toNat * g z),hd.diffContOnCl.circleAverage,
    zero_pow hp,zero_mul]

lemma vanishing_inv {g : ℂ → ℂ} (h : Differentiable ℂ g) {i : ℤ} (hi : i < 0) :
    (∫ x, mode i x * g ((mode 1 x)⁻¹) ∂law) = 0 := by
  rw [← integral_neg_eq_self]
  have he (x : Point) : (mode 1 (-x))⁻¹ = mode 1 x := by
    rw [mode_neg_point,show mode (-1) x = (mode 1 x)⁻¹ from fourier_neg.trans
      (inv_mode 1 x),inv_inv]
  simp_rw [he,mode_neg_point]
  exact vanishing_mode h (neg_pos.mpr hi)

lemma multiplier_entry (f : Symbol) (i j : ℤ) :
    ⟪basis i,multiplier f (basis j)⟫_ℂ = ∫ x, mode (j-i) x * f x ∂law := by
  rw [mode_basis,mode_basis,apply_toLp,ContinuousMap.inner_toLp]
  apply integral_congr_ae
  filter_upwards with x
  simp only [ContinuousMap.mul_apply,mode,sub_eq_add_neg,fourier_add,fourier_neg]
  ring

end Kpz.Profile.UniformColour.Certificate.Square.Circle
