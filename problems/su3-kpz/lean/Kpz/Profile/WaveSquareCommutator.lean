module

public import Kpz.Profile.WaveSquareAnnulus

/-!
# The first commutator on a square

On a circle the commutator with the shift has the mean trace kernel
multiplied by twice the second spectral parameter. Its norm estimate
uses the same annular bounds as the variation argument.
-/

@[expose] public section

noncomputable section

open Set Real MeasureTheory

namespace Kpz.Profile.UniformColour.Certificate.Square

variable {E : Type*} [NormedAddCommGroup E] {L t : ℝ} {m : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {W : ℂ → Ω → Operator m}

def ShiftKernel (J : E) (ν : Measure Ω) (W : ℂ → Ω → Operator m) : Prop :=
    (2*π)^2*‖J‖^2 =
      ∫ a in Ioc (-π) π, ∫ b in Ioc (-π) π,
        ‖2 * spectral 1 b * kernelMean ν W (spectral 1 a, spectral 1 b)‖^2

lemma angle_bound {f : ℝ → ℝ} {C : ℝ} (hp : ∀ t, 0 ≤ f t)
    (hf : ∀ t, |t| ≤ π → f t ≤ C) :
    (∫ t in Ioc (-π) π, f t) ≤ 2*π*C := by
  have hi : IntegrableOn (fun _ => C) (Ioc (-π) π) := integrableOn_const measure_Ioc_lt_top.ne
  refine le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall hp) hi ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hf t (abs_le.mpr ⟨ht.1.le,ht.2⟩)
  rw [setIntegral_const,Real.volume_real_Ioc_of_le (neg_le_self pi_pos.le),
    smul_eq_mul,sub_neg_eq_add,← two_mul]

theorem ShiftKernel.bound {J : E} (h : ShiftKernel J ν W) (hw : Law ν W t)
    (hL : 10^27 ≤ L) (hn : L^9 ≤ m) (ht : 0 ≤ t) (hb : t ≤ L) :
    ‖J‖ ≤ 2*10^18*L^3 := by
  have hl : 0 < L := lt_of_lt_of_le (by norm_num) hL
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  apply le_of_mul_le_mul_left _ (show 0 < (2*π)^2 by positivity)
  rw [h,pow_two (2*π),mul_assoc]
  apply angle_bound (fun _ => integral_nonneg fun _ => sq_nonneg _)
  intro a _
  apply angle_bound (fun _ => sq_nonneg _)
  intro b _
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  have h₀ (x : ℝ) : |(x:ℂ).im| ≤ 1/(10*L) := by simp; positivity
  have hs := hw.annulus_pair hL hn ht hb (h₀ a) (h₀ b)
  have hu : ‖spectral 1 b‖ = 1 := by simp [spectral,Complex.norm_exp_I_mul_ofReal]
  rw [cap_sq hl] at hs
  rw [norm_mul,norm_mul,hu,Complex.norm_ofNat]
  linarith only [hs]

end Kpz.Profile.UniformColour.Certificate.Square
