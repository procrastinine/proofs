import Kpz.Profile.WaveUniformAngularTransport

/-!
# Combining diagonal and endpoint estimates

The logarithms of the diagonal entries need only be controlled
one rank at a time. We take the Euclidean norm in the rank index
before applying the triangle inequality to the two changes of
basis and the diagonal entries.
-/

noncomputable section

open Matrix Real MeasureTheory
open scoped Matrix.Norms.L2Operator ENNReal

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ}

lemma real_second {f : Ξ → ℝ} (hf : MemLp f 2 μ) :
    lpNorm f 2 μ ^ 2 = ∫ y, f y^2 ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs]
  rw [← one_div,← Real.sqrt_eq_rpow,Real.sq_sqrt (integral_nonneg (fun y => sq_nonneg _))]

def diagonalLength (f : Fin n → Ξ → ℝ) (y : Ξ) := √(∑ i, f i y^2)

lemma diagonal_length (f : Fin n → Ξ → ℝ) (hf : ∀ i, MemLp (f i) 2 μ)
    {B : ℝ} (hb : 0 ≤ B) (he : ∀ i, lpNorm (f i) 2 μ ≤ B) :
    MemLp (diagonalLength f) 2 μ ∧ lpNorm (diagonalLength f) 2 μ ≤ B*√n := by
  have hi : Integrable (fun y => ∑ i, f i y^2) μ :=
    integrable_finsetSum _ fun i _ => (hf i).integrable_sq
  have hh (y) : diagonalLength f y ^ 2 = ∑ i, f i y ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hm : MemLp (diagonalLength f) 2 μ := by
    apply (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable)).mpr
    exact hi.congr (.of_forall fun x => (hh x).symm)
  refine ⟨hm,le_of_sq_le_sq ?_ (by positivity)⟩
  rw [real_second hm,mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
  simp only [hh]
  rw [integral_finsetSum _ (f := fun i y => f i y^2) (fun i _ => (hf i).integrable_sq)]
  refine (Finset.sum_le_sum (g := fun _ => B^2) (fun i _ => ?_)).trans_eq ?_
  · rw [← real_second (hf i)]
    exact pow_le_pow_left₀ lpNorm_nonneg (he i) 2
  simp [mul_comm]

variable [IsProbabilityMeasure μ]

lemma endpoint_length (hn : 0 < n) (X : Factor μ n) (hX : Frame X n) :
    MemLp (amplitude X.value) 2 μ ∧ lpNorm (amplitude X.value) 2 μ ≤ allowance n*√n := by
  have he := hX.endpoint hn
  have hv : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have hb := he.estimate hv
  rw [X.rms hn he.integrable_sq] at hb
  rw [amplitude_norm X.measurable_sq]
  exact ⟨X.amplitude_mem hn he.integrable_sq,(div_le_iff₀ (by positivity)).mp hb⟩

private lemma split_length {X Y Z : SquareMatrix n}
    (hx : X.det ≠ 0) (hy : Y.det ≠ 0) (hz : Z.det ≠ 0) :
    √(stretchSq (X*Z*Y)) ≤ √(stretchSq X) + √(stretchSq Y) + √(stretchSq Z) := by
  linarith only [stretch_triangle (det_mul_ne hx hz) hy,stretch_triangle hx hz]

theorem factor_length (hn : 0 < n) (X Y : Factor μ n) (hX : Frame X n) (hY : Frame Y n)
    (f : Fin n → Ξ → ℝ) (hf : ∀ i, MemLp (f i) 2 μ)
    {B : ℝ} (hb : 0 ≤ B) (he : ∀ i, lpNorm (f i) 2 μ ≤ B)
    {W : Ξ → SquareMatrix n} (hw : ∀ i j, Measurable (fun y => W y i j))
    (hs : ∀ᵐ y ∂μ, ∃ Z : SquareMatrix n, W y = X.value y*Z*Y.value y ∧ Z.det ≠ 0 ∧
      stretchSq Z = ∑ j, f j y^2) :
    Integrable (fun y => stretchSq (W y)) μ ∧
      size μ W ≤ (2*allowance n+B)*√n := by
  obtain ⟨hx,hx'⟩ := endpoint_length hn X hX
  obtain ⟨hy,hy'⟩ := endpoint_length hn Y hY
  obtain ⟨hz,hz'⟩ := diagonal_length f hf hb he
  have hm : Measurable (fun y => stretchSq (W y)) := Finset.measurable_sum (Finset.range n)
    (fun i _ => (logarithms_measurable hw i).pow_const 2)
  have hg := (hx.add hy).add hz
  have h₁ : ∀ᵐ y ∂μ, ‖amplitude W y‖ ≤
      (amplitude X.value + amplitude Y.value + diagonalLength f) y := by
    filter_upwards [hs,X.invertible,Y.invertible] with y hu h₁ h₂
    obtain ⟨Z,hw,hd,he⟩ := hu
    simp only [amplitude,Real.norm_of_nonneg (Real.sqrt_nonneg _),Pi.add_apply,hw,diagonalLength]
    rw [← he]
    exact split_length h₁ h₂ hd
  have h₂ : AEStronglyMeasurable (amplitude W) μ := hm.sqrt.aestronglyMeasurable
  constructor
  · simpa only [amplitude,Real.sq_sqrt (stretchSq_nonneg _)] using
      (hg.mono' h₂ h₁).integrable_sq
  rw [← amplitude_norm hm,← toReal_eLpNorm]
  refine (ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae_real h₂ h₁)).trans ?_
  rw [toReal_eLpNorm]
  refine (lpNorm_add_le (hx.add hy) (by norm_num)).trans ?_
  have hh := lpNorm_add_le (g := amplitude Y.value) hx (by norm_num)
  linarith only [hh,hx',hy',hz']

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
