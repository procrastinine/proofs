import Kpz.Experiment.TransferSymmetry

/-! A quadratic lower bound on the right tail and a cubic upper bound on the left
tail exclude every reflection center, also after a nondegenerate affine change of variables. -/
noncomputable section
open Filter MeasureTheory Set Real
open scoped Topology ENNReal
namespace Kpz.Experiment

/-- The tail test allows atoms. Reflection of the open right tail lies inside the
closed left tail, which suffices for the contradiction. -/
theorem no_center_of_asymmetric_tails (ν : ProbabilityMeasure ℝ) {k : ℝ} (hk : 0<k)
    (hr : ∀ᶠ x : ℝ in atTop, exp (-x^2) ≤ (ν : Measure ℝ).real (Ioi x))
    (hl : ∀ᶠ x : ℝ in atTop, (ν : Measure ℝ).real (Iic (-x)) ≤ exp (-k*x^3)) (c : ℝ) :
    ¬ SymmetricAbout ν c := by
  intro hs
  obtain ⟨R,hR⟩ := eventually_atTop.mp hr
  obtain ⟨L,hL⟩ := eventually_atTop.mp hl
  obtain ⟨x,hxL,hxR,hxc,hxk⟩ := ((eventually_ge_atTop L).and ((eventually_ge_atTop (R-2*c)).and
    ((eventually_ge_atTop |2*c|).and (eventually_gt_atTop (4/k))))).exists
  have hx : 0<x := (by positivity : 0<4/k).trans hxk
  have hquad : (x+2*c)^2 < k*x^3 := by
    have hb := abs_le.mp hxc
    have hsquare : (x+2*c)^2 ≤ (2*x)^2 := sq_le_sq' (by linarith) (by linarith)
    apply hsquare.trans_lt
    have hkx := (div_lt_iff₀ hk).mp hxk
    nlinarith [mul_pos (sub_pos.mpr hkx) (sq_pos_of_pos hx)]
  have eq := congrArg (fun M : Measure ℝ => M (Iic (-x))) hs
  change ((ν : Measure ℝ).map (fun y => 2*c-y)) (Iic (-x)) = _ at eq
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic] at eq
  have hincl : Ioi (x+2*c) ⊆ (fun y : ℝ => 2*c-y) ⁻¹' Iic (-x) := by
    intro y (hy : x+2*c<y)
    change 2*c-y ≤ -x
    linarith
  have hm : (ν : Measure ℝ).real (Ioi (x+2*c)) ≤ (ν : Measure ℝ).real (Iic (-x)) :=
    ENNReal.toReal_mono (measure_ne_top _ _) ((measure_mono hincl).trans_eq eq)
  have he := (hR (x+2*c) (by linarith)).trans (hm.trans (hL x hxL))
  exact (not_le.mpr (Real.exp_lt_exp.mpr (by linarith : -k*x^3 < -(x+2*c)^2))) he

/-- Pull back a reflection center under an invertible affine transformation. -/
theorem center_of_affine_center (ν : Measure ℝ) {a : ℝ} (ha : a≠0) (b c : ℝ)
    (h : SymmetricAbout (ν.map (fun x => a*x+b)) c) : SymmetricAbout ν ((c-b)/a) := by
  let f (x : ℝ) := a*x+b
  let g (y : ℝ) := (y-b)/a
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hrev : Measurable (fun y : ℝ => 2*c-y) := by fun_prop
  have undo : (ν.map f).map g = ν := by
    rw [Measure.map_map hg hf,show g ∘ f = id from funext (fun x => by dsimp [f,g]; field_simp; ring), Measure.map_id]
  have conj : (g ∘ (fun y : ℝ => 2*c-y)) ∘ f = fun x => 2*((c-b)/a)-x := by
    funext x; dsimp [f,g]; field_simp; ring
  have hh := congrArg (fun M : Measure ℝ => M.map g) h
  change ((ν.map f).map (fun y => 2*c-y)).map g = (ν.map f).map g at hh
  rwa [Measure.map_map hg hrev,Measure.map_map (hg.comp hrev) hf,conj,undo] at hh

theorem no_affine_center_of_asymmetric_tails (ν : ProbabilityMeasure ℝ) {k : ℝ} (hk : 0<k)
    (hr : ∀ᶠ x : ℝ in atTop, exp (-x^2) ≤ (ν : Measure ℝ).real (Ioi x))
    (hl : ∀ᶠ x : ℝ in atTop, (ν : Measure ℝ).real (Iic (-x)) ≤ exp (-k*x^3))
    {a : ℝ} (ha : a≠0) (b c : ℝ) : ¬ SymmetricAbout ((ν : Measure ℝ).map (fun x => a*x+b)) c :=
  fun h => no_center_of_asymmetric_tails ν hk hr hl _ (center_of_affine_center ν ha b c h)

/-- No sequence of deterministically rescaled sign-symmetric transfers can converge to a
nondegenerate affine copy of a law with the two displayed tail estimates. -/
theorem exclude_affine_limit_of_asymmetric_tails {μ : ℕ → ProbabilityMeasure ℝ}
    (hs : ∀ n, (μ n : Measure ℝ).map Neg.neg = μ n) (scale center : ℕ → ℝ)
    (ν : ProbabilityMeasure ℝ) {k : ℝ} (hk : 0<k)
    (hr : ∀ᶠ x : ℝ in atTop, exp (-x^2) ≤ (ν : Measure ℝ).real (Ioi x))
    (hl : ∀ᶠ x : ℝ in atTop, (ν : Measure ℝ).real (Iic (-x)) ≤ exp (-k*x^3))
    {a : ℝ} (ha : a≠0) (b : ℝ) :
    ¬ Tendsto (fun n => (μ n).map (fun j => (j-center n)/scale n)) atTop (𝓝 (ν.map (fun x => a*x+b))) := by
  intro H
  obtain ⟨c,hc⟩ := transfer_rescaling_limit hs scale center H
  exact no_affine_center_of_asymmetric_tails ν hk hr hl ha b c hc

end Kpz.Experiment
