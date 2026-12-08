import Kpz.Transport.MomentsSpatial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Brillouin-zone integration for the variance of charge transferred through a single bond. -/
noncomputable section
open Filter Set Real MeasureTheory Matrix
open scoped Topology ENNReal
namespace Kpz.Transport

def brillouin : Measure ℝ := ENNReal.ofReal (2*π)⁻¹ • volume.restrict (Ioc (-π) π)
instance : IsProbabilityMeasure brillouin := by
  constructor
  rw [brillouin,Measure.smul_apply,Measure.restrict_apply_univ,Real.volume_Ioc,smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity)]
  rw [show (2*π)⁻¹ * (π - -π) = 1 by field_simp; ring]; norm_num

theorem ae_brillouin : ∀ᵐ k ∂brillouin, k ≠ 0 ∧ |k| ≤ π := by
  unfold brillouin
  apply Measure.ae_smul_measure
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (show ∀ᵐ k : ℝ, k ≠ 0 by rw [ae_iff]; simp)] with k hk hk0
  exact ⟨hk0,abs_le.mpr ⟨hk.1.le,hk.2⟩⟩

theorem Dk_ge_abs_jordan {k : ℝ} (hk : |k| ≤ π) : 2/π*|k| ≤ Dk k := by
  have h := Dk_ge_jordan (abs_nonneg k) hk
  rcases abs_cases k with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · simpa [h₁] using h
  · simpa [Dk,h₁,neg_div,Real.sin_neg] using h

theorem ae_brillouin_Dk : ∀ᵐ k ∂brillouin, 0 < Dk k := ae_brillouin.mono fun k h =>
  (mul_pos (div_pos (by norm_num) pi_pos) (abs_pos.mpr h.1)).trans_le (Dk_ge_abs_jordan h.2)

private def fejerQuot (n : ℕ) (k : ℝ) := (1-cos (n*k))/(1-cos k)

private theorem cosine_average (n : ℕ) (hn : n ≠ 0) : (∫ k : ℝ, cos (n*k) ∂brillouin) = 0 := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  rw [brillouin,integral_smul_measure, ← intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),
    intervalIntegral.integral_comp_mul_left _ hn',integral_cos,mul_neg,sin_neg,Real.sin_nat_mul_pi]
  simp

private theorem fejer_step (n : ℕ) :
    ∀ᵐ k ∂brillouin, fejerQuot (n+2) k = 2*fejerQuot (n+1) k - fejerQuot n k + 2*cos ((n+1:ℕ)*k) := by
  filter_upwards [ae_brillouin_Dk] with k hk
  have hD := Dk_sq k
  have hden : 1-cos k ≠ 0 := by nlinarith [sq_pos_of_pos hk]
  dsimp [fejerQuot]
  push_cast
  have ha := Real.cos_add ((n+1)*k) k
  have hb := Real.cos_sub ((n+1)*k) k
  rw [show ((n:ℝ)+1)*k+k=(n+2)*k by ring] at ha
  rw [show ((n:ℝ)+1)*k-k=n*k by ring] at hb
  field_simp [hden]; rw [mul_comm k ((n:ℝ)+1)]; linarith

private theorem fejer_average (n : ℕ) : Integrable (fejerQuot n) brillouin ∧
    (∫ k, fejerQuot n k ∂brillouin) = n := by
  have hz : fejerQuot 0 = fun _ => 0 := by funext k; simp [fejerQuot]
  have h1 : fejerQuot 1 =ᵐ[brillouin] fun _ => 1 := by
    filter_upwards [ae_brillouin_Dk] with k hk
    have hD := Dk_sq k
    have hden : 1-cos k ≠ 0 := by nlinarith [sq_pos_of_pos hk]
    simp [fejerQuot,hden]
  induction n using Nat.twoStepInduction with
  | zero => simp [hz]
  | one => exact ⟨(integrable_const _).congr h1.symm,by rw [integral_congr_ae h1]; simp⟩
  | more n h₀ h₁ =>
    have hc : Integrable (fun k : ℝ => cos ((n+1:ℕ)*k)) brillouin := by
      apply (integrable_const (1:ℝ)).mono' (by fun_prop)
      exact ae_of_all _ fun k => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _
    have hi := ((h₁.1.const_mul 2).sub h₀.1).add (hc.const_mul 2)
    have hs := fejer_step n
    refine ⟨hi.congr (hs.mono fun _ h => h.symm),?_⟩
    rw [integral_congr_ae hs,integral_add (f := fun k => 2*fejerQuot (n+1) k - fejerQuot n k) ((h₁.1.const_mul 2).sub h₀.1) (hc.const_mul 2),
      integral_sub (h₁.1.const_mul 2) h₀.1,integral_const_mul,integral_const_mul,cosine_average _ (by omega),h₀.2,h₁.2]
    push_cast; ring

private theorem fejer_int (x : ℤ) (k : ℝ) : (1-cos (k*x))/(1-cos k) = fejerQuot x.natAbs k := by
  rw [fejerQuot,Nat.cast_natAbs,Int.cast_abs]
  rcases abs_cases (x:ℝ) with ⟨hx,_⟩ | ⟨hx,_⟩
  · rw [hx,mul_comm]
  · rw [hx,neg_mul,cos_neg,mul_comm]

theorem brillouin_spatial {c : Consts} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (X : Chain c H) (t : ℝ) :
    (∫ k : ℝ, 2*(1-Ckt X k t)/(Dk k)^2 ∂brillouin) = X1 X t := by
  let f (x : ℤ) (k : ℝ) := X.ct t x * fejerQuot x.natAbs k
  have hi (x : ℤ) : Integrable (f x) brillouin := (fejer_average x.natAbs).1.const_mul _
  have he (k : ℝ) : 2*(1-Ckt X k t)/(Dk k)^2 = ∑' x : ℤ, f x k := by
    rw [Dk_sq,show 2-2*cos k = 2*(1-cos k) by ring, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0), one_sub_Ckt,
      ← tsum_div_const]
    congr 1; funext x; dsimp [f]; rw [mul_div_assoc,fejer_int]
  have hn (x : ℤ) : (∫ k, ‖f x k‖ ∂brillouin) = |X.ct t x| * |(x:ℝ)| := by
    have hp (k : ℝ) : 0 ≤ fejerQuot x.natAbs k := by
      apply div_nonneg <;> exact sub_nonneg.mpr (cos_le_one _)
    simp only [f, Real.norm_eq_abs,abs_mul,abs_of_nonneg (hp _),integral_const_mul,(fejer_average x.natAbs).2,Nat.cast_natAbs,Int.cast_abs]
  have hs : Summable fun x : ℤ => ∫ k, ‖f x k‖ ∂brillouin := by
    simp_rw [hn]
    simpa [mul_comm] using summable_ct X t 1 (by norm_num)
  simp_rw [he]
  rw [← integral_tsum_of_summable_integral_norm hi hs,X1]
  congr 1; funext x; dsimp only [f]; rw [integral_const_mul,(fejer_average x.natAbs).2,Nat.cast_natAbs,Int.cast_abs,mul_comm]

end Kpz.Transport
