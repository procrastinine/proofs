import Kpz.ModeExclusion.BlockWindow

/-!
# Conservation in the ordered window limit

At fixed window size the response is evaluated against its
triangular weight. As the window grows its frequencies concentrate
at zero, where the response is one.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ} {x y : ℤ} {v w : Hs d}

open Real MeasureTheory Kpz.Profile Kpz.Transport Kpz.Profile.UniformColour
open Kpz.Profile.UniformColour.Certificate Kpz.Profile.UniformColour.Certificate.Clock
open scoped ENNReal

variable {G : ℝ → ℝ} {N M t : ℕ}

lemma spatial_iterate {E : Type*} [MetricSpace E] {f : ℕ → ℕ → E} {g : ℕ → E} {z : E}
    (hu : Tendsto g atTop (𝓝 z)) (hv : ∀ᶠ M in atTop, Tendsto (f M) atTop (𝓝 (g M))) :
    Tendsto (fun p : ℕ × ℕ => f p.1 p.2) spatialLimit (𝓝 z) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  rw [spatialLimit,eventually_curry_iff]
  filter_upwards [hv,Metric.tendsto_nhds.mp hu (ε/2) (by positivity)] with M hm hg
  filter_upwards [Metric.tendsto_nhds.mp hm (ε/2) (by positivity)] with N hn
  exact (dist_triangle _ (g M) _).trans_lt (by linarith)

def windowValue (G : ℝ → ℝ) (t M : ℝ) :=
  cosineIncrement (fun p => response G (p/M*t^(2/3:ℝ))) 1

lemma window_limit (h : StrongLimit q G) (hd : 2 ≤ d) (hh : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) (hn : chi q = 1) (t M : ℕ) (hm : 0 < M) :
    Tendsto (fun N => (⟪forward (powerPulse q N M 1) N t,powerPulse q N M 1⟫_ℂ).re)
      atTop (𝓝 (windowValue G t M)) := by
  have he : Tendsto (fun N : ℝ => cosineIncrement
      (fun p => chargeCos q (p/M/N^2) (N^3*t)) 1) atTop (𝓝 (windowValue G t M)) := by
    apply cosineIncrement_tendsto
    · refine .of_forall fun N => Continuous.measurable ?_
      exact (chargeCos_continuous hd hh h0 ht _).comp
        ((continuous_id.div_const _).div_const _)
    · exact .of_forall fun _ _ => chargeCos_bounds hd hh h0 ht _ _
    · exact .of_forall fun p => scaled_lag h hd hh h0 ht (Nat.cast_nonneg t) (p/M)
  refine (he.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  rw [first_fourier hh h0 ht hn hN hm,Function.comp_apply,mul_pow,
    sq_sqrt (Nat.cast_nonneg _)]
  simp only [div_div]

lemma window_grows (h : StrongLimit q G) (hd : 2 ≤ d) (hh : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) (t : ℝ) :
    Tendsto (windowValue G t) atTop (𝓝 1) := by
  have he : cosineIncrement (fun _ => 1) 1 = 1 := by
    simpa [cosineIncrement] using (chord_mass 1).2
  rw [← he]
  refine cosineIncrement_tendsto (M := fun M p => response G (p/M*t^(2/3:ℝ))) ?_ ?_ ?_ 1
  · refine .of_forall fun _ => Continuous.measurable ?_
    have hg := h.continuous
    unfold response
    fun_prop
  · exact .of_forall fun _ _ => h.response_bounds hd hh h0 ht _
  · refine .of_forall fun p => ?_
    have hg : Continuous (response G) := by
      have hg := h.continuous
      unfold response
      fun_prop
    have hx : Tendsto (fun M : ℝ => p/M*t^(2/3:ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop (a:=p) tendsto_id).mul_const (t^(2/3:ℝ))
    simpa [Function.comp_def,response] using (hg.tendsto 0).comp hx


lemma positive_blocks :
    ∀ᶠ p : ℕ × ℕ in spatialLimit, 0 < p.1 ∧ 0 < p.2 := by
  rw [spatialLimit,eventually_curry_iff]
  filter_upwards [eventually_gt_atTop (0:ℕ)] with M hM
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  exact ⟨hM,hN⟩

lemma microscopic_limit {E : Type*} [TopologicalSpace E] {f : ℕ → E} {x : E}
    (h : Tendsto f atTop (𝓝 x)) :
    Tendsto (fun p : ℕ × ℕ => f p.2) spatialLimit (𝓝 x) :=
  spatialLimit_of_tendsto (f:=fun _ N => f N) (.of_forall fun _ => h)

theorem first_conservation (h : StrongLimit q G) (hd : 2 ≤ d) (hh : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) (hn : chi q = 1) (t : ℕ) :
    Tendsto (fun p : ℕ × ℕ =>
      ‖forward (powerPulse q p.2 p.1 1) p.2 t - powerPulse q p.2 p.1 1‖)
      spatialLimit (𝓝 0) := by
  have hs := spatial_iterate (f := fun M N =>
    (⟪forward (powerPulse q N M 1) N t,powerPulse q N M 1⟫_ℂ).re)
    ((window_grows h hd hh h0 ht (t:ℝ)).comp tendsto_natCast_atTop_atTop)
    ((eventually_gt_atTop (0:ℕ)).mono fun M hM => window_limit h hd hh h0 ht hn t M hM)
  have hx := (tendsto_const_nhds (x := (2:ℝ)) |>.sub (hs.const_mul 2)).sqrt
  norm_num at hx
  refine hx.congr' ?_
  filter_upwards [positive_blocks] with p hp
  rw [← Real.sqrt_sq (norm_nonneg _),norm_sub_sq (𝕜:=ℂ),RCLike.re_to_complex,
    forward,Bond.norm_U,first_norm hh ht hn hp.2 hp.1]
  congr 1
  ring

end Kpz.ModeExclusion.Microscopic
