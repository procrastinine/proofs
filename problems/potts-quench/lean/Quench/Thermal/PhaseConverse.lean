module

public import Quench.Thermal.Midpoint

/-!
# Recovering the transfer phase from the equilibrium profile

Equality at a single complex separation saturates the bound from
positivity. Every spectral phase must therefore agree with the
prescribed one. This avoids identifying individual coefficients
in a series expansion of the reference cylinder.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped Real ComplexConjugate

namespace Quench.Thermal

variable {ρ : Measure Transfer} {x b : ℝ} {C : ℝ → ℝ → ℝ}

theorem phaseFactor_norm (x : ℝ) (p : Transfer) : ‖phaseFactor x p‖ = 1 :=
  norm_exp_ofReal_mul_I _

theorem phaseFactor_re (x : ℝ) (p : Transfer) :
    (phaseFactor x p).re ≤ 1 := (re_le_norm _).trans_eq (phaseFactor_norm _ _)

theorem phase_signal (x : ℝ) (p : Transfer) :
    exp (x*(π*I)) * transferWave π (translate π 1) p =
      (transferHeat 1 p:ℂ) * conj (phaseFactor x p) := by
  rw [transferHeat,decay,transferWave,translate,phaseFactor,← exp_conj,
    ofReal_exp,← Complex.exp_add,← Complex.exp_add,map_mul,conj_ofReal,conj_I]
  push_cast
  congr 1
  ring

theorem phase_saturation (h : TransferGrowth ρ b) (x : ℝ) :
    Phase ρ x ↔ exp (x*(π*I)) * spatial ρ π (translate π 1) = spatial ρ 0 1 := by
  have ht : spatial ρ 0 1 = ↑(∫ p, transferHeat 1 p ∂ρ) := by
    simp [spatial,transferWave,transferHeat,decay,← integral_complex_ofReal]
  let G (p : Transfer) := (transferHeat 1 p:ℂ) * conj (phaseFactor x p)
  have hg : exp (x*(π*I)) * spatial ρ π (translate π 1) = ∫ p, G p ∂ρ := by
    rw [spatial,← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ (phase_signal x))
  rw [hg,ht,← integral_complex_ofReal]
  constructor
  · intro hp
    apply integral_congr_ae
    filter_upwards [hp] with p h
    simp only [G,phaseFactor_one.mpr h,map_one,mul_one]
  intro he
  have hi := h.integrable 1 one_pos
  have hj : Integrable G ρ := by
    refine hi.mono' (by unfold G transferHeat decay phaseFactor;fun_prop)
      (ae_of_all _ fun p => ?_)
    unfold G
    rw [norm_mul,norm_real,Real.norm_of_nonneg (show 0 ≤ transferHeat 1 p from (decay_pos _ _).le),norm_conj,
      phaseFactor_norm,mul_one]
  have hf : ∀ p, (G p).re = transferHeat 1 p * (phaseFactor x p).re := by
    intro p
    simp [G,mul_re]
  have hz : (∫ p, transferHeat 1 p - (G p).re ∂ρ) = 0 := by
    rw [integral_sub hi (show Integrable (fun p => (G p).re) ρ from hj.re)]
    have hh := integral_re hj
    simp only [RCLike.re_to_complex,he,integral_complex_ofReal,ofReal_re] at hh
    rw [hh,sub_self]
  have h₀ : 0 ≤ (fun p => transferHeat 1 p - (G p).re) := by
    intro p
    dsimp only [Pi.zero_apply]
    rw [hf]
    exact sub_nonneg.mpr (mul_le_of_le_one_right (decay_pos _ _).le (phaseFactor_re _ _))
  have ha := (integral_eq_zero_iff_of_nonneg h₀ (hi.sub hj.re)).mp hz
  filter_upwards [ha] with p hp
  change transferHeat 1 p - (G p).re = 0 at hp
  rw [hf,sub_eq_zero] at hp
  have hr : (phaseFactor x p).re = 1 := mul_left_cancel₀
    (show transferHeat 1 p ≠ 0 from (decay_pos _ _).ne') (hp.symm.trans (mul_one _).symm)
  have hn := Complex.normSq_eq_norm_sq (phaseFactor x p)
  rw [Complex.normSq_apply,phaseFactor_norm,hr] at hn
  exact phaseFactor_one.mp (Complex.ext hr (by rw [one_im];nlinarith))

theorem TransferGrowth.spatial_continuous (h : TransferGrowth ρ b) {r : ℝ} (hr : 0 < r) :
    Continuous (fun θ => spatial ρ θ r) :=
  continuous_of_dominated (F := fun θ => transferWave θ r)
    (fun θ => (transferWave_measurable _ _).aestronglyMeasurable)
    (fun θ => ae_of_all _ fun p => (transferWave_norm θ r p).le)
    (h.integrable _ hr) (ae_of_all _ fun _ => by unfold transferWave;fun_prop)

theorem TransferGrowth.ratio_fixed (h : TransferGrowth ρ b) (he : Represents (spatial ρ) C)
    (ha : Agree C (normalized x)) {θ : ℝ} (hθ : θ ∈ Icc 0 (2*π))
    {z : ℂ} (hz : 0 < z.re) : ratio (spatial ρ) x θ z = (intensity x : ℂ)⁻¹ := by
  refine analytic_eq_right (F := ratio (spatial ρ) x θ) (G := fun _ => (intensity x:ℂ)⁻¹)
    (fun _ hw => (h.analytic θ hw).mul (inverseBranch_analytic x θ hw))
    (fun _ _ => analyticAt_const) ?_ _ hz
  intro r hr
  have h₁ : EqOn (fun θ => spatial ρ θ r) (fun θ => (normalized x r θ : ℂ)) (Ioo 0 (2*π)) :=
    fun t ht => (he t ht r hr).trans (congrArg ofReal (ha r hr.ne' ⟨ht.1,ht.2.le⟩))
  have h₂ := h₁.closure (h.spatial_continuous hr)
    (continuous_ofReal.comp ((cylinder_continuous x hr).div_const _))
  rw [closure_Ioo (by positivity : (0:ℝ) ≠ 2*π)] at h₂
  have h₃ : spatial ρ θ r = ↑(normalized x r θ) := h₂ hθ
  have hp := cylinder_gap hr θ
  rw [ratio,h₃,inverseBranch_real x θ hr,normalized,cylinder,Real.rpow_neg hp.le,← ofReal_mul,
    ← ofReal_inv,ofReal_inj]
  have hn := (Real.rpow_pos_of_pos hp x).ne'
  rw [div_mul_eq_mul_div,inv_mul_cancel₀ hn,one_div]

theorem TransferGrowth.phase_of_agree (h : TransferGrowth ρ b) (he : Represents (spatial ρ) C)
    (ha : Agree C (normalized x)) : Phase ρ x := by
  have h₁ := h.ratio_fixed he ha (θ := π) ⟨Real.pi_pos.le,by linarith [Real.pi_pos]⟩
    (z := translate π 1) (by rw [translate_re,one_re];exact one_pos)
  have h₂ := h.ratio_fixed he ha (θ := π+π) ⟨by positivity,by linarith⟩
    (z := 1) (by simp)
  have heq := h₁.trans h₂.symm
  rw [ratio,ratio,inverseBranch_shift,← mul_assoc,mul_comm (spatial ρ π _)] at heq
  have hn : inverseBranch x (π+π) 1 ≠ 0 := by
    rw [← ofReal_one,inverseBranch_real x _ one_pos]
    exact ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (cylinder_gap one_pos _) _).ne'
  have hp : spatial ρ (π+π) 1 = spatial ρ 0 1 := by
    rw [show π+π = 0+2*π by ring]
    simp only [spatial,transferWave_period]
  rw [phase_saturation h,← hp]
  exact mul_right_cancel₀ hn heq

end Quench.Thermal
end
