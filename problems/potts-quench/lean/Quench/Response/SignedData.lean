module

public import Quench.Response.FrameDensity

/-!
# Positive times and positive momenta suffice

Reality of the commutator response and simultaneous spacetime reflection
fix the other three quadrants. The identities hold already at finite
lattice scale and agree with the continuum energy integral.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Complex
open scoped ComplexConjugate

namespace Quench

theorem conj_interval (f : ℝ → ℂ) (a b : ℝ) :
    conj (∫ t in a..b, f t) = ∫ t in a..b, conj (f t) := by
  simp only [intervalIntegral,map_sub,integral_conj]

theorem labResponse_real (μ : Measure Lab) (X T : ℝ) :
    conj (labResponse μ X T) = labResponse μ X T := by
  rw [labResponse,← integral_conj]
  apply integral_congr_ae
  refine ae_of_all _ fun q => ?_
  dsimp only
  rw [labCurrent,map_mul,map_sub,conj_I,starRingEnd_self_apply]
  ring

theorem labResponse_neg (μ : Measure Lab) (X T : ℝ) :
    labResponse μ X (-T) = -labResponse μ (-X) T := by
  rw [labResponse,labResponse,← integral_neg]
  apply integral_congr_ae
  refine ae_of_all _ fun q => ?_
  have he : labWave q X (-T) = conj (labWave q (-X) T) := by
    simp only [labWave,map_mul,conj_wave]
    simp only [wave,mul_neg,neg_mul,neg_neg]
  dsimp only
  rw [labCurrent,labCurrent,he,starRingEnd_self_apply]
  ring

theorem siteLoss_real (μ : Measure Lab) (X s : ℝ) : conj (siteLoss μ X s) = siteLoss μ X s := by
  simp only [siteLoss,conj_interval,labResponse_real]

theorem siteLoss_neg (μ : Measure Lab) (X s : ℝ) : siteLoss μ X (-s) = siteLoss μ (-X) s := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := s) (labResponse μ X)
  rw [neg_zero, intervalIntegral.integral_symm 0 (-s)] at h
  simp only [labResponse_neg,intervalIntegral.integral_neg,neg_inj] at h
  exact h.symm

theorem latticeLoss_neg_momentum (μ : Measure Lab) (n κ s : ℝ) :
    latticeLoss μ n (-κ,s) = conj (latticeLoss μ n (κ,s)) := by
  simp only [latticeLoss,latticeSum,map_mul,conj_inv,conj_ofReal,conj_tsum,
    siteLoss_real,conj_wave,neg_neg]

theorem latticeLoss_neg_time (μ : Measure Lab) (n κ s : ℝ) :
    latticeLoss μ n (κ,-s) = conj (latticeLoss μ n (κ,s)) := by
  rw [← latticeLoss_neg_momentum]
  simp only [latticeLoss,latticeSum,siteLoss_neg,neg_neg]
  rw [← tsum_comp_neg (fun j : ℤ => wave κ (j/n) * siteLoss μ (j/n) s)]
  simp only [Int.cast_neg,neg_div,wave,mul_neg,neg_mul]

theorem energyCurve_neg_momentum (x γ κ s : ℝ) :
    energyCurve x γ (-κ) s = conj (energyCurve x γ κ s) := by
  simp only [energyCurve,spectralMode,energyDensity,abs_neg,neg_sq,map_mul,conj_ofReal,
    ← integral_conj,conj_interval,conj_wave,neg_neg,neg_mul]

theorem energyCurve_reflect (x γ κ s : ℝ) :
    energyCurve x γ κ (-s) = conj (energyCurve x γ κ s) := by
  rw [energyCurve_neg_time,← energyCurve_neg_momentum]
  simp only [energyCurve,spectralMode,energyDensity,neg_sq,abs_neg,neg_neg,mul_neg,neg_mul]

variable {ι : Type*} {ν : ι → Measure Lab} {N : ι → ℝ} {l : Filter ι}
  {γ x A κ s : ℝ}

def Observed (ν : ι → Measure Lab) (N : ι → ℝ) (l : Filter ι) (x γ A κ s : ℝ) : Prop :=
  Tendsto (fun i => latticeLoss (ν i) (N i) (κ,s)) l (𝓝 (A * energyCurve x γ κ s))

theorem Observed.neg_momentum (h : Observed ν N l x γ A κ s) :
    Observed ν N l x γ A (-κ) s := by
  simpa only [Observed, Function.comp_def,latticeLoss_neg_momentum,energyCurve_neg_momentum,
    map_mul,conj_ofReal] using (continuous_conj.tendsto _).comp h

theorem Observed.neg_time (h : Observed ν N l x γ A κ s) :
    Observed ν N l x γ A κ (-s) := by
  simpa only [Observed, Function.comp_def,latticeLoss_neg_time,energyCurve_reflect,
    map_mul,conj_ofReal] using (continuous_conj.tendsto _).comp h

def PositiveQuench (ν : ι → Measure Lab) (N : ι → ℝ) (l : Filter ι) (x γ A : ℝ) : Prop :=
  Ici 0 ×ˢ Ici 0 ⊆ closure {y | 0 < y.1 ∧ 0 < y.2 ∧ Observed ν N l x γ A y.1 y.2}

theorem QuenchLimit.positive (h : QuenchLimit ν N l x γ A) (hx : 0 < x) (hx' : x < 1) :
    PositiveQuench ν N l x γ A := by
  have hr : ResponseLimit ν N l (fun y => A * curve x γ y.1 y.2) := h
  unfold PositiveQuench
  rw [← closure_Ioi,← closure_prod_eq]
  apply closure_mono
  rintro ⟨u,t⟩ ⟨hu,ht⟩
  refine ⟨hu,ht,?_⟩
  simpa only [Observed,curve_eq_energy hx hx'] using hr.at (u,t)

theorem PositiveQuench.dense (h : PositiveQuench ν N l x γ A) (hx : 0 < x) (hx' : x < 1) :
    DenseQuench ν N l x γ A := by
  intro y
  let F (z : ℝ × ℝ) := (if 0 ≤ y.1 then z.1 else -z.1, if 0 ≤ y.2 then z.2 else -z.2)
  have hc : Continuous F := by unfold F;split_ifs <;> fun_prop
  have he : F (|y.1|,|y.2|) = y := by
    have h (u : ℝ) : (if 0 ≤ u then |u| else -|u|) = u := by
      split_ifs with hu
      · exact abs_of_nonneg hu
      · rw [abs_of_neg (lt_of_not_ge hu),neg_neg]
    simp only [F,h]
  have hp := mem_closure_image hc.continuousAt (h (show (|y.1|,|y.2|) ∈ Ici 0 ×ˢ Ici 0
    from ⟨abs_nonneg _,abs_nonneg _⟩))
  rw [he] at hp
  refine closure_mono ?_ hp
  rintro _ ⟨z,⟨_,_,hz⟩,rfl⟩
  change Tendsto (fun i => latticeLoss (ν i) (N i) (F z)) l
    (𝓝 (A * curve x γ (F z).1 (F z).2))
  rw [curve_eq_energy hx hx']
  unfold F
  split_ifs
  · exact hz
  · exact hz.neg_time
  · exact hz.neg_momentum
  · exact hz.neg_time.neg_momentum

end Quench
end
