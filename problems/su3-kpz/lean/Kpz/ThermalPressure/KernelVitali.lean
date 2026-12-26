import Kpz.Profile.WaveStripKernel
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Complex.Conformal.Vitali

/-!
# A strip kernel from locally bounded finite approximations

The approximations are holomorphic in each rapidity separately. Pointwise
convergence is needed only when both arguments are real.
-/

noncomputable section

open Filter Metric Set Complex Kpz.Profile.Cut
open scoped Topology

namespace Kpz.ThermalPressure

lemma strip_convex : Convex ℝ strip := by
  have he : strip = Complex.imLm ⁻¹' Set.Ioo (-(1/2:ℝ)) (1/2) := by
    ext z
    change |z.im| < (1/2:ℝ) ↔ -(1/2:ℝ) < z.im ∧ z.im < 1/2
    exact abs_lt
  rw [he]
  exact (convex_Ioo (𝕜:=ℝ) (-(1/2:ℝ)) (1/2)).linear_preimage Complex.imLm

/-- The real axis accumulates at the origin inside the strip. -/
lemma real_accumulates : AccPt (0:ℂ) (𝓟 (Set.range ((↑) : ℝ → ℂ))) := by
  rw [accPt_iff_frequently_nhdsNE,frequently_nhdsWithin_iff,frequently_iff]
  intro U hU
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨((r/2:ℝ):ℂ),hb ?_,⟨r/2,rfl⟩,?_⟩
  · rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  · exact fun h => (half_pos hr).ne' (Complex.ofReal_injective h)

/-- Separately holomorphic approximations to a kernel on the strip. -/
structure StripApproximation (F : ℕ → ℂ → ℂ → ℂ) (f : ℝ → ℝ → ℂ) : Prop where
  left : ∀ n, ∀ z ∈ strip, DifferentiableOn ℂ (fun w => F n w z) strip
  right : ∀ n, ∀ w ∈ strip, DifferentiableOn ℂ (F n w) strip
  bounded : ∀ a ∈ strip, ∀ b ∈ strip, ∃ U ∈ 𝓝 a, ∃ V ∈ 𝓝 b, ∃ M : ℝ,
    ∀ n, ∀ w ∈ U, ∀ z ∈ V, ‖F n w z‖ ≤ M
  real : ∀ u v : ℝ, Tendsto (fun n => F n u v) atTop (𝓝 (f u v))

private lemma compact_bound {F : ℕ → ℂ → ℂ}
    (hb : ∀ a ∈ strip, ∃ U ∈ 𝓝 a, ∃ M : ℝ, ∀ n, ∀ z ∈ U, ‖F n z‖ ≤ M) :
    TauCeti.IsLocallyBoundedOn F strip := by
  intro K hK hc
  refine hc.induction_on (p:=fun S => ∃ C, ∀ i, ∀ z ∈ S, ‖F i z‖ ≤ C)
    ⟨0,fun _ _ h => h.elim⟩ (fun S T hst ⟨C,h⟩ => ⟨C,fun i z hz => h i z (hst hz)⟩)
    (fun S T ⟨C,h⟩ ⟨D,g⟩ => ⟨max C D,fun i z hz => hz.elim
      (fun hz => (h i z hz).trans (le_max_left _ _))
      (fun hz => (g i z hz).trans (le_max_right _ _))⟩) ?_
  intro a ha
  obtain ⟨U,hU,M,h⟩ := hb a (hK ha)
  exact ⟨U,mem_nhdsWithin_of_mem_nhds hU,M,h⟩

private lemma line_limit {F : ℕ → ℂ → ℂ} (hf : ∀ n, DifferentiableOn ℂ (F n) strip)
    (hb : ∀ a ∈ strip, ∃ U ∈ 𝓝 a, ∃ M : ℝ, ∀ n, ∀ z ∈ U, ‖F n z‖ ≤ M)
    (hr : ∀ u : ℝ, ∃ w, Tendsto (fun n => F n u) atTop (𝓝 w)) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g strip ∧
      ∀ z ∈ strip, Tendsto (fun n => F n z) atTop (𝓝 (g z)) := by
  obtain ⟨g,hg,h⟩ := TauCeti.vitali (A:=Set.range ((↑) : ℝ → ℂ)) strip_open
    strip_convex.isPreconnected hf (compact_bound hb)
    (by rintro _ ⟨x,rfl⟩; exact strip_real x)
    (by simpa using strip_real 0) real_accumulates
    (by rintro _ ⟨x,rfl⟩; exact hr x)
  exact ⟨g,hg,fun z hz => h.tendsto_at hz⟩

/-- A locally bounded function on the bistrip is jointly continuous if it is
holomorphic in each argument. -/
lemma joint_continuous {K : ℂ → ℂ → ℂ}
    (hl : ∀ z ∈ strip, DifferentiableOn ℂ (fun w => K w z) strip)
    (hr : ∀ w ∈ strip, DifferentiableOn ℂ (K w) strip)
    (hb : ∀ a ∈ strip, ∀ b ∈ strip, ∃ U ∈ 𝓝 a, ∃ V ∈ 𝓝 b, ∃ M : ℝ,
      ∀ w ∈ U ∩ strip, ∀ z ∈ V ∩ strip, ‖K w z‖ ≤ M) :
    ContinuousOn (Function.uncurry K) (strip ×ˢ strip) := by
  rintro ⟨a,b⟩ ⟨ha,hb'⟩
  apply ContinuousAt.continuousWithinAt
  obtain ⟨U,hU,V,hV,M,hM⟩ := hb a ha b hb'
  obtain ⟨r,hr₀,hr'⟩ := Metric.mem_nhds_iff.mp (inter_mem hU (strip_open.mem_nhds ha))
  have hz : ∀ᶠ z in 𝓝 b, z ∈ V ∩ strip := inter_mem hV (strip_open.mem_nhds hb')
  have hs : Tendsto (fun p : ℂ × ℂ => 2*M/r * dist p.1 a + dist (K a p.2) (K a b))
      (𝓝 (a,b)) (𝓝 0) := by
    have h₁ : Tendsto (fun p : ℂ × ℂ => dist p.1 a) (𝓝 (a,b)) (𝓝 0) := by
      simpa using (continuous_fst.tendsto (a,b)).dist (tendsto_const_nhds (x:=a))
    have h₂ : Tendsto (fun p : ℂ × ℂ => dist (K a p.2) (K a b)) (𝓝 (a,b)) (𝓝 0) := by
      simpa using (((hr a ha).continuousOn.continuousAt
        (strip_open.mem_nhds hb')).tendsto.comp (continuous_snd.tendsto (a,b))).dist
          (tendsto_const_nhds (x:=K a b))
    simpa using (h₁.const_mul (2*M/r)).add h₂
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hs)
  filter_upwards [(continuous_fst.tendsto (a,b)).eventually (ball_mem_nhds a hr₀),
    (continuous_snd.tendsto (a,b)).eventually hz] with p hp hq
  refine (dist_triangle (K p.1 p.2) (K a p.2) (K a b)).trans (add_le_add_left ?_ _)
  refine dist_le_div_mul_dist_of_mapsTo_ball (f:=fun w => K w p.2) (c:=a)
    ((hl p.2 hq.2).mono fun w hw => (hr' hw).2) (fun w hw => ?_) hp
  rw [mem_closedBall,dist_eq_norm]
  exact (norm_sub_le _ _).trans (by
    linarith [hM w (hr' hw) p.2 hq,hM a (hr' (mem_ball_self hr₀)) p.2 hq])

/-- The approximations converge on the bistrip, and their limit is the
unique holomorphic kernel with the prescribed real values. -/
theorem StripApproximation.kernel {F : ℕ → ℂ → ℂ → ℂ} {f : ℝ → ℝ → ℂ}
    (h : StripApproximation F f) : ∃ K : StripKernel f, ∀ w ∈ strip, ∀ z ∈ strip,
      Tendsto (fun n => F n w z) atTop (𝓝 (K.K w z)) := by
  have hreal (v : ℝ) : ∃ g : ℂ → ℂ, DifferentiableOn ℂ g strip ∧
      ∀ w ∈ strip, Tendsto (fun n => F n w v) atTop (𝓝 (g w)) := by
    refine line_limit (F:=fun n w => F n w v) (fun n => h.left n v (strip_real v))
      (fun a ha => ?_) (fun u => ⟨_,h.real u v⟩)
    obtain ⟨U,hU,V,hV,M,hM⟩ := h.bounded a ha v (strip_real v)
    exact ⟨U,hU,M,fun n w hw => hM n w hw v (mem_of_mem_nhds hV)⟩
  choose g _ hg using hreal
  have hrow (w : ℂ) (hw : w ∈ strip) : ∃ q : ℂ → ℂ, DifferentiableOn ℂ q strip ∧
      ∀ z ∈ strip, Tendsto (fun n => F n w z) atTop (𝓝 (q z)) := by
    refine line_limit (fun n => h.right n w hw) (fun b hb => ?_) (fun v => ⟨_,hg v w hw⟩)
    obtain ⟨U,hU,V,hV,M,hM⟩ := h.bounded w hw b hb
    exact ⟨V,hV,M,fun n z hz => hM n w (mem_of_mem_nhds hU) z hz⟩
  choose! K hK ht using hrow
  have hleft (z : ℂ) (hz : z ∈ strip) : DifferentiableOn ℂ (fun w => K w z) strip := by
    obtain ⟨q,hq,hq'⟩ := line_limit (F:=fun n w => F n w z) (fun n => h.left n z hz)
      (fun a ha => by
        obtain ⟨U,hU,V,hV,M,hM⟩ := h.bounded a ha z hz
        exact ⟨U,hU,M,fun n w hw => hM n w hw z (mem_of_mem_nhds hV)⟩)
      (fun u => ⟨_,ht u (strip_real u) z hz⟩)
    exact hq.congr fun w hw => tendsto_nhds_unique (ht w hw z hz) (hq' w hw)
  refine ⟨⟨K,fun u v => tendsto_nhds_unique
    (ht u (strip_real u) v (strip_real v)) (h.real u v),hleft,hK,
    joint_continuous hleft hK fun a ha b hb => ?_⟩,ht⟩
  obtain ⟨U,hU,V,hV,M,hM⟩ := h.bounded a ha b hb
  exact ⟨U,hU,V,hV,M,fun w hw z hz => le_of_tendsto (ht w hw.2 z hz.2).norm
    (Eventually.of_forall fun n => hM n w hw.1 z hz.1)⟩

end Kpz.ThermalPressure
