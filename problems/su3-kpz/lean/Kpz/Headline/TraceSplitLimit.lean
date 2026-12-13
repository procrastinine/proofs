import Kpz.Headline.TraceSplitError
import Kpz.Headline.TraceTimed

/-!
# The limit of the comparison at decreasing widths

For each fixed time step, the two spatial phases converge separately
in the norm of their increments. Their limiting difference measures
the deviation from the spatial difference quotient.
-/

noncomputable section

open Real Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ComplexConjugate NNReal ProbabilityTheory

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Clock Kpz.Profile.UniformColour.Certificate.Clock.Data
open Kpz.Profile.Gauge Kpz.LaxFamily Angular.RankOne

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [Nonempty X] {D : Cut Ω} {d : ℕ} [NeZero d] [NeZero (d-1)]
  {Q q : Matrix (Fin d) (Fin d) ℂ}
  {F : Ω → Fin (d-1) → ℝ × ℝ → ℂ} {u : SignedLaw X}
  {A P T : Ω → ℝ} {κ : Kernel ℝ Y} [IsMarkovKernel κ]
  {n : ℕ} {S : Setting n d} {hS : IsDefiningSU S}
  {J : JointRows hS q Q κ}


namespace Comparison

open Kpz.Profile.Cut.JointRows

open Correlation

variable {G : Ω → Fin (d-1) → ℝ × ℝ → ℂ} {e h x B N : ℝ} {C : Cutoff}

def spatial (D : Cut Ω) (h x : ℝ) :=
  D.space (x+1/h)-(translate D h).space (1/h)

lemma spatial_finite (H : Model D F q) (h x : ℝ) :
    MemLp (spatial D h x) 2 D.ν := by
  have h₁ := one_sample H.measurable H.scale H.cost 0 (x+1/h)
  have h₂ := one_sample H.measurable H.scale H.cost h (1/h)
  change MemLp (1-D.space (x+1/h)) 2 D.ν at h₁
  have h₂' : MemLp (1-(translate D h).space (1/h)) 2 D.ν := by
    simpa only [translate,Cut.space,zero_add,Pi.sub_def,Pi.one_def] using h₂
  simpa only [spatial,sub_sub_sub_cancel_left] using h₂'.sub h₁

lemma spatial_norm (H : Model D F q) (h x : ℝ) :
    lpNorm (spatial D h x) 2 D.ν = D.norm h x := by
  rw [Cut.norm,← toReal_eLpNorm,← toReal_eLpNorm]
  apply congrArg ENNReal.toReal
  refine eLpNorm_congr_norm_ae (spatial_finite H h x).aestronglyMeasurable
    (shifted_memLp H.measurable H.scale H.cost h x).aestronglyMeasurable
    (.of_forall fun y => ?_)
  simp only [spatial,Pi.sub_apply,Cut.space,Cut.shifted,Cut.slope,translate,
    Function.comp_apply,zero_add]
  rw [phase_sub,phase_sub]
  congr 3
  ring

omit [NeZero d] [NeZero (d-1)] in
private lemma space_control (hs : SpatialEstimate D G C) (a : ℝ) :
    ∃ R : ℝ, ∀ (e : ℝ), 0 < e → e < 1/4 →
      Close D.ν (oscillation C G e a 0) (D.space a) (R*e^(1/6:ℝ)) := by
  obtain ⟨R,_,hr⟩ := hs |a| (abs_nonneg _)
  exact ⟨R,fun e he hu => hr e he hu a (le_mul_of_one_le_right (abs_nonneg a)
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos he (by linarith) (by norm_num)))⟩

lemma split_control (H : Model D F q) (hs : Translated D G C) (h x : ℝ) :
    ∃ R : ℝ, ∀ e : ℝ, 0 < e → e < 1/4 →
      MemLp (splitDifference C G h x e) 2 D.ν ∧
      |lpNorm (splitDifference C G h x e) 2 D.ν - D.norm h x| ≤ R*e^(1/6:ℝ) := by
  obtain ⟨A,ha⟩ := space_control hs.origin (x+1/h)
  obtain ⟨B,hb⟩ := space_control (hs h) (1/h)
  refine ⟨A+B,fun e he hu => ?_⟩
  have hv : Close D.ν (splitDifference C G h x e) (spatial D h x)
      (A*e^(1/6:ℝ)+B*e^(1/6:ℝ)) :=
    (ha e he hu).sub (hb e he hu)
  have hi := hv.finite.add (spatial_finite H h x)
  rw [sub_add_cancel] at hi
  rw [← spatial_norm H,add_mul]
  exact ⟨hi,(hv.compare hi).2⟩


private lemma near_zero : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e ∧ e < 1/4 :=
  Filter.Eventually.and (show ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e from self_mem_nhdsWithin)
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)))

lemma split_limit (H : Model D F q) (hf : Version D F G) (hs : Translated D G C)
    (h x : ℝ) :
    Tendsto (fun e => 2*total D.ν (splitSignal C G h x e))
      (𝓝[>] 0) (𝓝 (D.norm h x^2)) := by
  let := H.finite
  obtain ⟨R,hr⟩ := split_control H hs h x
  have ht : Tendsto (fun e => lpNorm (splitDifference C G h x e) 2 D.ν)
      (𝓝[>] 0) (𝓝 (D.norm h x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_ (small_rpow (by norm_num : (0:ℝ)<1/6) R)
    filter_upwards [near_zero] with e he
    simpa only [norm_norm,Real.norm_eq_abs,abs_abs] using (hr e he.1 he.2).2
  let b := (uniform_bounds C (NeZero.one_le : 1 ≤ d)).choose_spec
  obtain ⟨A,ha⟩ := H.damping_rate b (x+1/h) 0
  obtain ⟨B,hb⟩ := H.damping_rate b (1/h) 0
  have hu : Tendsto (fun e => 2*total D.ν (splitSignal C G h x e)-
      lpNorm (splitDifference C G h x e) 2 D.ν^2) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (small_rpow (by norm_num : (0:ℝ)<1/3) (A+B))
    filter_upwards [near_zero] with e he
    rw [Real.norm_eq_abs,add_mul]
    have hw := classical_window b he.1 he.2
    exact (split_error hf (hf.isometry H.isometry) hw h x (hr e he.1 he.2).1).trans
      (add_le_add (ha e he.1 he.2) (hb e he.1 he.2))
  simpa only [zero_add,sub_add_cancel] using hu.add (ht.pow 2)

lemma gap_limit (H : Model D F q) (hf : Version D F G) (hs : Translated D G C)
    (ht : TemporalEstimate D G C) (h x : ℝ) :
    Tendsto (gap D.ν C G h x) (𝓝[>] 0) (𝓝 (D.limitNorm x^2 - D.norm h x^2)) := by
  let := H.finite
  let b := (uniform_bounds C (NeZero.one_le : 1 ≤ d)).choose_spec
  have hu := (H.unit_time hf hs.origin ht x).sub (split_limit H hf hs h x)
  refine hu.congr' ?_
  filter_upwards [near_zero] with e he
  dsimp only [gap]
  rw [single_total hf (hf.isometry H.isometry) (classical_window b he.1 he.2)]
  rfl

end Comparison
end Kpz.Headline.Static
