module

public import Kpz.Profile.WaveUniformSemicircle

/-!
# A bound on the inward logarithmic derivative

On the semicircle the logarithm of the modulus has a continuous
nonnegative majorant. Near the ends of the arc the Lipschitz
estimate from the diameter gives a second majorant proportional
to the sine. Combining them gives polynomial upper bounds with
arbitrarily small excess in the first sine coefficient.
-/

@[expose] public section

noncomputable section

open Real Polynomial Set MeasureTheory Filter
open scoped Polynomial Topology

namespace Kpz.Profile.UniformColour.Certificate.Angular.Arc

variable {F : ℂ → ℂ} {a M : ℝ} {L : ℝ → ℝ}

private lemma sandwich {δ : ℝ} (hδ : 0 < δ) (hL : ContinuousOn L (Icc (0:ℝ) π)) :
    ∃ p : ℝ[X], ∀ θ ∈ Icc (0:ℝ) π, let b := (L θ + M*δ)/(sin θ+δ)
      b ≤ p.eval (cos θ) ∧ p.eval (cos θ) ≤ b + 2*δ := by
  let g := fun θ => (L θ + M*δ)/(sin θ+δ) + δ
  have hg : ContinuousOn g (Icc (0:ℝ) π) := by
    exact ((hL.add continuousOn_const).div
      (continuous_sin.continuousOn.add continuousOn_const)
      (fun _ ht => (add_pos_of_nonneg_of_pos (sin_nonneg_of_mem_Icc ht) hδ).ne')).add
        continuousOn_const
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 (g ∘ arccos)
    (hg.comp continuous_arccos.continuousOn (fun x _ => ⟨arccos_nonneg x,arccos_le_pi x⟩)) δ hδ
  refine ⟨p, ?_⟩
  intro θ ht
  have hb := abs_lt.mp (hp _ (abs_le.mp (abs_cos_le_one θ)))
  rw [Function.comp_apply,arccos_cos ht.1 ht.2] at hb
  dsimp only [g] at hb ⊢
  constructor <;> linarith only [hb.1,hb.2]

private lemma envelope {b u L M δ : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hL : 0 ≤ L) (hM : 0 ≤ M) (hδ : 0 < δ)
    (h : (L + M*δ)/(u+δ) ≤ b) (h' : b ≤ (L + M*δ)/(u+δ) + 2*δ) :
    min L (M*u) ≤ b*u ∧ b*u ≤ L + (M+2)*δ := by
  have hd : 0 < u + δ := by positivity
  have lo := (div_le_iff₀ hd).mp h
  constructor
  · rcases le_total M b with hm|hm
    · exact min_le_of_right_le (mul_le_mul_of_nonneg_right hm hu)
    exact min_le_of_left_le (by linarith only [lo,mul_le_mul_of_nonneg_right hm hδ.le])
  have h₀ : 0 ≤ (L+M*δ)/(u+δ) := by positivity
  have h₁ : (L+M*δ)/(u+δ)*u ≤ L+M*δ :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hδ.le) h₀).trans_eq
      (div_mul_cancel₀ _ hd.ne')
  linarith only [mul_le_mul_of_nonneg_right h' hu,h₁,
    mul_le_mul_of_nonneg_right hu' hδ.le]

private lemma Minor.approx (h : Minor F a) (hM : 0 ≤ M)
    (hm : ∀ θ ∈ Icc (0:ℝ) π, ‖F (arc θ)‖ ≤ exp (M*sin θ))
    (hL : ContinuousOn L (Icc (0:ℝ) π)) (hpos : ∀ θ ∈ Icc (0:ℝ) π, 0 ≤ L θ)
    (hb : ∀ θ ∈ Icc (0:ℝ) π, ‖F (arc θ)‖ ≤ exp (L θ))
    {δ : ℝ} (hδ : 0 < δ) :
    a ≤ 2/π * ((∫ θ in (0:ℝ)..π, L θ * sin θ) + (M+2)*δ*2) := by
  obtain ⟨p,hp⟩ := sandwich (M := M) hδ hL
  have hh (θ : ℝ) (ht : θ ∈ Icc (0:ℝ) π) := envelope
    (sin_nonneg_of_mem_Icc ht) (sin_le_one θ) (hpos θ ht) hM hδ (hp θ ht).1 (hp θ ht).2
  refine (h.polynomial p ?_).trans ?_
  · intro θ ht
    have h₁ := Real.exp_le_exp.mpr (hh θ ht).1
    rw [Real.exp_monotone.map_min] at h₁
    exact (le_min (hb θ ht) (hm θ ht)).trans h₁
  have hi : IntervalIntegrable (fun θ => L θ * sin θ) volume 0 π := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le pi_pos.le]
    exact hL.mul continuous_sin.continuousOn
  have hp' : IntervalIntegrable (fun θ => p.eval (cos θ)*sin θ*sin θ) volume 0 π :=
    (((p.continuous.comp continuous_cos).mul continuous_sin).mul continuous_sin).intervalIntegrable _ _
  have hq := intervalIntegral.integral_mono_on pi_pos.le hp'
    (hi.add ((continuous_sin.intervalIntegrable _ _).const_mul ((M+2)*δ))) (by
      intro θ ht
      simpa only [add_mul] using mul_le_mul_of_nonneg_right (hh θ ht).2
        (sin_nonneg_of_mem_Icc ht))
  rw [intervalIntegral.integral_add hi ((continuous_sin.intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul,integral_sin,cos_zero,cos_pi,
    show (1:ℝ) - -1 = 2 by norm_num] at hq
  exact mul_le_mul_of_nonneg_left hq (by positivity)

theorem Minor.poisson (h : Minor F a) (hL : ContinuousOn L (Icc (0:ℝ) π))
    (hpos : ∀ θ ∈ Icc (0:ℝ) π, 0 ≤ L θ)
    (hb : ∀ θ ∈ Icc (0:ℝ) π, ‖F (arc θ)‖ ≤ exp (L θ)) :
    a ≤ 2/π * ∫ θ in (0:ℝ)..π, L θ * sin θ := by
  obtain ⟨M,hM,hm⟩ := h.growth
  let W := fun δ : ℝ => 2/π * ((∫ θ in (0:ℝ)..π, L θ * sin θ) + (M+2)*δ*2)
  have hc : Continuous W := by unfold W; fun_prop
  have ht : Tendsto W (𝓝[>] 0) (𝓝 (W 0)) := hc.continuousWithinAt
  simpa only [W,mul_zero,zero_mul,add_zero] using ge_of_tendsto ht
    (by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact h.approx hM hm hL hpos hb hδ)

end Kpz.Profile.UniformColour.Certificate.Angular.Arc
