import Kpz.Profile.ScatterGaugeOffset

/-!
# Parameters for a moving spatial increment

First choose the frequency cutoff, then the number of separated
families, and finally the microscopic scaling parameter. The estimate
is uniform in the rapidities and in the parameter of motion.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily
open scoped ProbabilityTheory
namespace Kpz.Profile.Gauge
open Scatter Cut Cut.Contact Cut.Contact.Scales Optical

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
  {n d m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {α : Type} [Fintype α] {N δ t Z H T : ℝ}

def spatialError (d n : ℕ) (Z T δ μ u : ℝ) :=
  2*(2*macroError d n (4*(d+1:ℝ)) ((1+((d:ℝ)+4)*δ)*Z) μ (2*δ^2) u T +
    8*(((d:ℝ)+4)*δ*Z)^2)*T + 16/T

lemma spatial_parameters (d n : ℕ) (Z : ℝ) {ε η : ℝ} (he : 0 < ε) (hη : 0 < η) :
    ∃ (m : ℕ) (δ T : ℝ), 1 ≤ m ∧ 0 < δ ∧ δ ≤ η ∧ δ ≤ 1/8 ∧ 0 < T ∧
      ∀ᶠ N : ℝ in atTop, T ≤ N^2 ∧ spatialError d n Z T δ (1/m) (1/N^2) < ε := by
  let T := 32/ε
  have ht : 0 < T := by unfold T;positivity
  have h₁ : spatialError d n Z T 0 0 0 < ε := by
    simp only [spatialError,macroError,T,mul_zero,zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),
      zero_add,add_zero]
    field_simp
    linarith
  have hc : Continuous (fun x => spatialError d n Z T x x 0) := by
    unfold spatialError macroError
    fun_prop
  have h₀ : Tendsto (fun m : ℕ => 1/(m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨m,hm,hδ,hδ',h₁'⟩ := ((eventually_ge_atTop (1:ℕ)).and
    ((h₀.eventually (ge_mem_nhds hη)).and ((h₀.eventually (ge_mem_nhds
      (by norm_num : (0:ℝ) < 1/8))).and
      ((hc.continuousAt.tendsto.comp h₀).eventually (gt_mem_nhds h₁))))).exists
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from hm)
  refine ⟨m,1/(m:ℝ),T,hm,by positivity,hδ,hδ',ht,?_⟩
  have hu : Continuous (spatialError d n Z T (1/m) (1/m)) := by
    unfold spatialError macroError
    fun_prop
  have hp : Tendsto (fun x : ℝ => x^2) atTop atTop := tendsto_pow_atTop (by decide)
  have hv : Tendsto (fun N : ℝ => 1/N^2) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hp
  exact (hp.eventually (eventually_ge_atTop T)).and
    ((hu.continuousAt.tendsto.comp hv).eventually (gt_mem_nhds h₁'))

end Kpz.Profile.Gauge
