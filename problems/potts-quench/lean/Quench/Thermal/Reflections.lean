module

public import Quench.Thermal.Chain

/-!
# The midpoint pair on a real strip

Separate reflections make the midpoint pair real and symmetric about
the origin in space and the midpoint in angle. The energy bounds give
joint continuity at every interior angle.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped Real ENNReal ComplexConjugate

namespace Quench.Thermal

variable {ν : ℕ → Measure Lab} {σ : ℕ → ℝ → FiniteMeasure ℝ}
  {N : ℕ → ℝ} {A c b a θ : ℝ} {μ : Measure Lab}

def flipP : Lab ≃ₜ Lab :=
  ⟨⟨reflectP,reflectP,by intro q;simp [reflectP],by intro q;simp [reflectP]⟩,
    by unfold reflectP;fun_prop,by unfold reflectP;fun_prop⟩

def flipE : Lab ≃ₜ Lab :=
  ⟨⟨reflectE,reflectE,by intro q;simp [reflectE],by intro q;simp [reflectE]⟩,
    by unfold reflectE;fun_prop,by unfold reflectE;fun_prop⟩

theorem reflected_limit [IsFiniteMeasure μ] (hl : CompactLimit ν atTop μ)
    (e : Lab ≃ₜ Lab) (he : ∀ i, (ν i).map e = ν i) : μ.map e = μ := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  rw [integral_map (f := fun q => f q) e.continuous.aemeasurable f.continuous.aestronglyMeasurable]
  refine tendsto_nhds_unique
    (hl (f ∘ e) (f.continuous.comp e.continuous) (f.hasCompactSupport.comp_homeomorph e))
    ((hl f f.continuous f.hasCompactSupport).congr (fun i => ?_))
  exact (congrArg (fun ρ => ∫ q, f q ∂ρ) (he i)).symm.trans
    (integral_map (f := fun q => f q) e.continuous.aemeasurable f.continuous.aestronglyMeasurable)

theorem Chain.limit_reflections (h : Chain ν σ N A c b) [IsFiniteMeasureOnCompacts μ]
    (hl : CompactLimit ν atTop μ) : Reflections μ := by
  have _ := (h.limit_moments hl).finite
  exact ⟨reflected_limit hl flipP (fun i => (h.reflection i).1),
    reflected_limit hl flipE (fun i => (h.reflection i).2)⟩

theorem midpointWave_factor (q : Lab) (r θ : ℝ) :
    midpointWave r θ q = wave q.1 r * ↑(energyFactor (π-θ) q) := by
  rw [midpointWave,wave,energyFactor,ofReal_exp,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem midpointWave_energy (q : Lab) (r θ : ℝ) :
    ‖midpointWave r θ q‖ = energyFactor (π-θ) q := by
  rw [midpointWave_factor,norm_mul,norm_wave,one_mul,norm_real]
  exact Real.norm_of_nonneg (Real.exp_pos _).le

theorem midpoint_reflectP (h : Reflections μ) (r θ : ℝ) :
    midpoint μ (-r:ℝ) θ = midpoint μ r θ := by
  conv_rhs => rw [midpoint,← h.1,integral_map (φ := reflectP) flipP.continuous.aemeasurable
    (by unfold midpointWave;fun_prop)]
  apply integral_congr_ae
  refine ae_of_all _ fun q => ?_
  change midpointWave (↑(-r):ℂ) θ q = midpointWave r θ (reflectP q)
  rw [midpointWave_factor,midpointWave_factor]
  simp [reflectP,wave,energyFactor]

theorem midpoint_reflectE (h : Reflections μ) (r θ : ℝ) :
    midpoint μ r (↑(2*π-θ):ℂ) = midpoint μ r θ := by
  conv_rhs => rw [midpoint,← h.2,integral_map (φ := reflectE) flipE.continuous.aemeasurable
    (by unfold midpointWave;fun_prop)]
  apply integral_congr_ae
  refine ae_of_all _ fun q => ?_
  change midpointWave r (↑(2*π-θ):ℂ) q = midpointWave r θ (reflectE q)
  simp only [midpointWave_factor,reflectE,energyFactor]
  rw [show (π-(2*π-θ))*q.2 = (π-θ)* -q.2 by ring]

theorem Reflections.real (h : Reflections μ) (r θ : ℝ) :
    midpoint μ r θ = ↑(pair μ r θ) := by
  have he : midpoint μ (↑(-r):ℂ) θ = conj (midpoint μ r θ) := by
    simp only [midpoint,← integral_conj]
    apply integral_congr_ae
    refine ae_of_all _ fun q => ?_
    simp only [midpointWave_factor]
    simp [wave,← Complex.exp_conj]
  rw [midpoint_reflectP h] at he
  apply Complex.ext
  · rfl
  · rw [ofReal_im]
    have hh := congrArg im he
    rw [conj_im] at hh
    linarith

theorem Reflections.midpoint_pair (h : Reflections μ) : MidpointPair μ (pair μ) :=
  fun _ _ _ _ => h.real _ _

theorem Reflections.spatial (h : Reflections μ) (r : ℝ) : pair μ (-r) = pair μ r := by
  ext1 θ
  exact congrArg Complex.re (midpoint_reflectP h r θ)

theorem Reflections.temporal (h : Reflections μ) (r θ : ℝ) :
    pair μ r (2*π-θ) = pair μ r θ := congrArg Complex.re (midpoint_reflectE h r θ)

theorem angle_margin (hθ : θ ∈ Ioo 0 (2*π)) :
    ∃ a ∈ Ioo 0 π, |π-θ| < a := by
  have hh : |π-θ| < π := by rw [abs_lt];constructor <;>linarith [hθ.1,hθ.2]
  obtain ⟨a,ha,ha'⟩ := exists_between hh
  exact ⟨a,⟨(abs_nonneg _).trans_lt ha,ha'⟩,ha⟩

theorem energyFactor_le {s : ℝ} (ha : |s| ≤ a) (q : Lab) :
    energyFactor s q ≤ energyWeight a q := by
  rw [energyFactor,energyWeight,Real.exp_le_exp]
  exact (le_abs_self _).trans (by rw [abs_mul];exact mul_le_mul_of_nonneg_right ha (abs_nonneg _))

theorem ExponentialMoments.factor_integrable (h : ExponentialMoments μ Prod.snd)
    (hθ : θ ∈ Ioo 0 (2*π)) : Integrable (energyFactor (π-θ)) μ := by
  obtain ⟨a,ha,hh⟩ := angle_margin hθ
  refine (h a ha).mono' (by unfold energyFactor;fun_prop) (ae_of_all _ fun q => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ energyFactor (π-θ) q from (Real.exp_pos _).le)]
  exact energyFactor_le hh.le q

theorem ExponentialMoments.pair_continuous (h : ExponentialMoments μ Prod.snd)
    (r : ℝ) (hθ : θ ∈ Ioo 0 (2*π)) : ContinuousAt (Function.uncurry (pair μ)) (r,θ) := by
  obtain ⟨a,ha,hh⟩ := angle_margin hθ
  refine continuous_re.continuousAt.comp (f := fun x : Lab => midpoint μ x.1 x.2)
    (continuousAt_of_dominated (F := fun x : Lab => midpointWave x.1 x.2)
    (.of_forall fun _ => by unfold midpointWave;fun_prop) ?_ (h a ha)
    (ae_of_all _ fun q => by unfold midpointWave;fun_prop))
  have hc : Continuous (fun x : Lab => |π-x.2|) := by fun_prop
  filter_upwards [(hc.tendsto (r,θ)).eventually (gt_mem_nhds hh)] with x hx
  exact ae_of_all _ fun q => (midpointWave_energy q _ _).trans_le (energyFactor_le hx.le _)

theorem ExponentialMoments.spatial_continuous (h : ExponentialMoments μ Prod.snd)
    (hθ : θ ∈ Ioo 0 (2*π)) : Continuous (fun r => pair μ r θ) :=
  continuous_iff_continuousAt.mpr fun r =>
    (h.pair_continuous r hθ).comp (f := fun r => (r,θ)) (by fun_prop)

end Quench.Thermal
end
