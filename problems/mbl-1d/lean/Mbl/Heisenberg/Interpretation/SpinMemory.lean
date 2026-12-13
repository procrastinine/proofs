module

public import Mbl.Heisenberg.Interpretation.TimeLimit
public import Mbl.Heisenberg.Theorem
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Disorder-averaged memory of an initially polarized spin

In equation (1.2) the volume limit is taken first. The uniform comparison
between two observation windows gives a long-time limit of the disorder
average. The lower bound from Theorem 1.1 survives the average without
any measurable choice of the sample-dependent coefficient.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open MeasureTheory Filter Mbl.Counting
open scoped Topology Matrix.Norms.L2Operator

/-- Equation (1.2) uses the field-averaged spin response at the origin. -/
def spinMemory (W : ℝ) := triangular (spinProfile W 0)

variable (W : ℝ) {T S : ℝ}

private lemma weighted (hT : 0 < T) :
    Integrable (Function.uncurry (fun t ω => 2*(T-t)/T^2 * lineCorr W ω 0 0 t))
      ((volume.restrict (Set.Ioc 0 T)).prod disorder) := by
  have hw : Continuous (fun t : ℝ => 2*(T-t)/T^2) := by fun_prop
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp
    (hw.intervalIntegrable (μ := volume) 0 T)
  apply (Integrable.comp_fst hi disorder).mono
  · exact (measurable_uncurry_of_continuous_of_measurable
      (fun ω => hw.mul (lineCorr_continuous W ω 0 0))
      (fun t => measurable_const.mul (continuous_lineCorr W 0 0 t).measurable)).aestronglyMeasurable
  refine ae_of_all _ fun ⟨t,ω⟩ => ?_
  simp only [Function.uncurry,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _)
    ((Real.norm_eq_abs _).trans_le (lineCorr_le_one _ _ _ _ _))

lemma integrable_spin_memory (hT : 0 < T) :
    Integrable (fun ω => triangular (thermalCorr W ω 0) T) disorder := by
  simp_rw [triangular,thermalCorr_zero,intervalIntegral.integral_of_le hT.le]
  exact (weighted W hT).integral_prod_right

theorem spinMemory_eq_integral (hT : 0 < T) :
    spinMemory W T = ∫ ω, triangular (thermalCorr W ω 0) T ∂disorder := by
  simp_rw [spinMemory,triangular,spinProfile,thermalCorr_zero,
    intervalIntegral.integral_of_le hT.le,← integral_const_mul]
  exact integral_integral_swap (weighted W hT)

/-- The second expression in (1.2). The squared norm is the normalized
Hilbert–Schmidt norm in each volume, and the volume limit precedes the
time limit. -/
theorem spinMemory_eq_mean_square (hT : 0 < T) :
    spinMemory W T = ∫ ω, limUnder atTop (fun Λ : Finset ℤ =>
      Mbl.Memory.hsSq (Mbl.LateTime.mean (Mbl.Memory.orbit (H Λ W ω) (Z Λ 0)) T)) ∂disorder := by
  rw [spinMemory_eq_integral W hT]
  apply integral_congr_ae
  filter_upwards [fields_bounded] with ω hω
  have hv := thermal_memory_limit W 0 zero_le_one hω T
  have he (Λ : Finset ℤ) :
      Thermal.finite Λ W ω 0 = Mbl.Memory.corr (H Λ W ω) (Z Λ 0) := by
    funext t
    rw [Thermal.finite_zero,finiteCorr,Mbl.Memory.corr,Mbl.LateTime.normalizedTrace,
      Matrix.trace_mul_comm]
  simp_rw [he, Block.triangular_corr (H_selfAdjoint _ _ _).isHermitian
    (Z_selfAdjoint _ _).isHermitian] at hv
  exact hv.limUnder_eq.symm

theorem spinMemory_unit (hT : 0 < T) : spinMemory W T ∈ Set.Icc (0:ℝ) 1 := by
  rw [spinMemory_eq_integral W hT]
  have h := fields_bounded.mono fun ω hω => thermal_memory_unit W 0 zero_le_one hω hT
  refine ⟨integral_nonneg_of_ae (h.mono fun _ hv => hv.1),?_⟩
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono_ae (integrable_spin_memory W hT) (integrable_const (1:ℝ)) (h.mono fun _ hv => hv.2)

theorem spinMemory_compare (hS : 0 < S) (hT : 0 < T) :
    spinMemory W T ≤ spinMemory W S + 2*S/T := by
  rw [spinMemory_eq_integral W hT, spinMemory_eq_integral W hS]
  have h : ∀ᵐ ω ∂disorder, triangular (thermalCorr W ω 0) T ≤
      triangular (thermalCorr W ω 0) S + 2*S/T := by
    filter_upwards [fields_bounded] with ω hω
    exact le_of_tendsto_of_tendsto (thermal_memory_limit W 0 zero_le_one hω T)
      ((thermal_memory_limit W 0 zero_le_one hω S).add_const _) (Eventually.of_forall
        fun Λ => thermal_window_compare W 0 ω Λ hS hT)
  have hi := integrable_spin_memory W hS
  have hb := integral_mono_ae (integrable_spin_memory W hT) (hi.add (integrable_const _)) h
  simpa only [Pi.add_apply,integral_add hi (integrable_const _),integral_const,
    probReal_univ,one_smul] using hb

/-- No lower bound on W is needed for the long-time limit. -/
theorem spinMemory_limit :
    Tendsto (spinMemory W) atTop (𝓝 (sInf (spinMemory W '' Set.Ioi 0))) :=
  window_limit (fun _ ht => (spinMemory_unit W ht).1)
    (fun _ _ hs ht => spinMemory_compare W hs ht)

/-- Averaging the sample limits gives the same result as taking the
infimum of the averaged measurements over all positive window lengths. -/
theorem spinMemory_infimum :
    sInf (spinMemory W '' Set.Ioi 0) =
      ∫ ω, sInf (triangular (thermalCorr W ω 0) '' Set.Ioi 0) ∂disorder := by
  refine tendsto_nhds_unique (spinMemory_limit W) ?_
  have ht : Tendsto (fun T : ℝ => ∫ ω, triangular (thermalCorr W ω 0) T ∂disorder) atTop
      (𝓝 (∫ ω, sInf (triangular (thermalCorr W ω 0) '' Set.Ioi 0) ∂disorder)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      ((eventually_gt_atTop (0:ℝ)).mono fun _ h => (integrable_spin_memory W h).aestronglyMeasurable)
      ?_ (integrable_const _) ((thermal_plateau W).mono fun _ h => h 0)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    filter_upwards [fields_bounded] with ω hω
    have hm := thermal_memory_unit W 0 zero_le_one hω hT
    rw [Real.norm_of_nonneg hm.1]
    exact hm.2
  exact ht.congr' ((eventually_gt_atTop (0:ℝ)).mono fun T hT => (spinMemory_eq_integral W hT).symm)

/-- If random variables have a common strictly positive lower bound
for almost every sample, their expectations are bounded away from zero.
Only a countable family is needed to test failure of the conclusion. -/
theorem uniform_integral_lower {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : ι → Ω → ℝ}
    (hi : ∀ i, Integrable (f i) μ)
    (hl : ∀ᵐ ω ∂μ, ∃ b : ℝ, 0 < b ∧ ∀ i, b ≤ f i ω) :
    ∃ b : ℝ, 0 < b ∧ ∀ i, b ≤ ∫ ω, f i ω ∂μ := by
  by_contra! hn
  choose i hc using fun n : ℕ => hn (1/((n:ℝ)+1)) (by positivity)
  let g := fun ω => ⨅ n : ℕ, f (i n) ω
  have hg : ∀ᵐ ω ∂μ, 0 < g ω ∧ ∀ n, g ω ≤ f (i n) ω := by
    filter_upwards [hl] with ω hω
    obtain ⟨b,hb,h⟩ := hω
    have hb' : BddBelow (Set.range fun n => f (i n) ω) := by
      refine ⟨b,?_⟩
      rintro _ ⟨n,rfl⟩
      exact h _
    exact ⟨hb.trans_le (le_ciInf (fun n => h (i n))),fun n => ciInf_le hb' n⟩
  have hm : AEMeasurable g μ := .iInf fun n => (hi (i n)).aemeasurable
  have hi' : Integrable g μ := (hi (i 0)).mono' hm.aestronglyMeasurable (hg.mono
    fun ω hω => (Real.norm_of_nonneg hω.1.le).trans_le (hω.2 0))
  have hg' : 0 ≤ᵐ[μ] g := hg.mono fun _ h => h.1.le
  have hp : 0 < ∫ ω, g ω ∂μ := by
    refine (integral_nonneg_of_ae hg').lt_of_ne fun h => ?_
    have he := (integral_eq_zero_iff_of_nonneg_ae hg' hi').mp h.symm
    obtain ⟨ω,hω,h'⟩ := (hg.and he).exists
    exact hω.1.ne' h'
  obtain ⟨n,hn'⟩ := exists_nat_one_div_lt hp
  exact hn'.not_ge ((integral_mono_ae hi' (hi _) (hg.mono fun _ h => h.2 n)).trans (hc n).le)

/-- A deterministic lower bound on the averaged memory follows from
the sample bound at inverse temperature zero. -/
theorem MemoryBound.averaged {W ζ : ℝ} (h : MemoryBound W 0 ζ) :
    ∃ B : ℝ, 0 < B ∧ ∀ T : ℝ, 1 ≤ T → B*T^(-ζ) ≤ spinMemory W T := by
  let F := fun T : Set.Ici (1:ℝ) => fun ω => (T:ℝ)^ζ * triangular (thermalCorr W ω 0) T
  have hi (T : Set.Ici (1:ℝ)) : Integrable (F T) disorder :=
    (integrable_spin_memory W (zero_lt_one.trans_le T.property)).const_mul _
  have hl : ∀ᵐ ω ∂disorder, ∃ b : ℝ, 0 < b ∧ ∀ T, b ≤ F T ω := by
    filter_upwards [h] with ω hω
    obtain ⟨b,hb,ht⟩ := hω
    refine ⟨b,hb,fun T => ?_⟩
    have hT : (0:ℝ) < T := zero_lt_one.trans_le T.property
    have he := ht T T.property
    rw [Real.rpow_neg hT.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity),mul_comm] at he
    exact he
  obtain ⟨B,hB,hf⟩ := uniform_integral_lower hi hl
  refine ⟨B,hB,fun T hT => ?_⟩
  have ht := zero_lt_one.trans_le hT
  rw [Real.rpow_neg ht.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity),
    spinMemory_eq_integral W ht,mul_comm,← integral_const_mul]
  exact hf ⟨T,hT⟩

theorem heisenberg_spin_memory {W : ℝ} (hW : 1 < W) (hL : 1000 ≤ Real.log (Real.log W)) :
    ∃ B : ℝ, 0 < B ∧ ∀ T : ℝ, 1 ≤ T →
      B*T^(-exponent (1/262144) W) ≤ spinMemory W T :=
  ((heisenberg_explicit hW hL).2.2 0).averaged

end Mbl.Heisenberg
