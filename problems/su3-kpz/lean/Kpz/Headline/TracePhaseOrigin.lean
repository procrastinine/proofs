module

public import Kpz.Headline.TraceWindow

/-!
# Reading a spatial phase from products of unitary coordinates

The exact momentum marginal permits a varying momentum probe in the weak
limit. On each fixed shell, bounded pointwise convergence of this probe
suffices. A global upper bound for the microscopic discrepancy then passes
to the full infinite measure.
-/

@[expose] public section
noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology

namespace Kpz.Headline.Static

open Kpz.Profile.UniformColour.Certificate.Clock

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {p : X → ℝ} {F : X → ℂ} {G : ℝ → ℂ}
  {l H : ℝ}

namespace Chord

def band (l H : ℝ) (z : ℝ) := (shell id l H).indicator (fun _ => (1:ℝ)) z

lemma band_integrable (hl : 0 < l) (H : ℝ) : Integrable (band l H) momentumMeasure :=
  Views.Cluster.integrable_shell hl H

lemma band_fun {g : ℝ → ℝ} (hg : Measurable g) (hb : ∀ z, ‖g z‖ ≤ 1)
    (hl : 0 < l) (H : ℝ) :
    Integrable (fun z => band l H z * g z) momentumMeasure :=
  (band_integrable hl H).mul_bdd hg.aestronglyMeasurable (.of_forall hb)

lemma re_bound (z : ℂ) (hz : ‖z‖ = 1) : ‖z.re‖ ≤ 1 := by
  rw [Real.norm_eq_abs,← hz]
  exact Complex.abs_re_le_norm z

lemma im_bound (z : ℂ) (hz : ‖z‖ = 1) : ‖z.im‖ ≤ 1 := by
  rw [Real.norm_eq_abs,← hz]
  exact Complex.abs_im_le_norm z

private lemma chord (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖z-w‖^2 = 2*(1-w.re*z.re-w.im*z.im) := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,hz,hw,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

lemma shell_formula (hp : Measurable p) (hρ : μ.map p = momentumMeasure)
    (hF : Measurable F) (hu : ∀ x, ‖F x‖ = 1) (hG : Measurable G) (hv : ∀ z, ‖G z‖ = 1)
    (hl : 0 < l) (H : ℝ) :
    IntegrableOn (fun x => ‖F x - G (p x)‖^2) (shell p l H) μ ∧
    (∫ x in shell p l H, ‖F x - G (p x)‖^2 ∂μ) =
      2*((∫ z, band l H z ∂momentumMeasure)
        - (∫ x, band l H (p x) * (G (p x)).re * (F x).re ∂μ)
        - (∫ x, band l H (p x) * (G (p x)).im * (F x).im ∂μ)) := by
  have hi := band_integrable hl H
  have hr := band_fun (Complex.continuous_re.measurable.comp hG)
    (fun z => re_bound _ (hv z)) hl H
  have hj := band_fun (Complex.continuous_im.measurable.comp hG)
    (fun z => im_bound _ (hv z)) hl H
  rw [← hρ] at hi hr hj
  have hi' : Integrable (fun x => band l H (p x)) μ := hi.comp_measurable hp
  have hr' : Integrable (fun x => band l H (p x)*(G (p x)).re*(F x).re) μ :=
    (hr.comp_measurable hp).mul_bdd (Complex.continuous_re.measurable.comp hF).aestronglyMeasurable
      (.of_forall fun x => re_bound _ (hu x))
  have hj' : Integrable (fun x => band l H (p x)*(G (p x)).im*(F x).im) μ :=
    (hj.comp_measurable hp).mul_bdd (Complex.continuous_im.measurable.comp hF).aestronglyMeasurable
      (.of_forall fun x => im_bound _ (hu x))
  have he : (shell p l H).indicator (fun x => ‖F x-G (p x)‖^2) =
      fun x => 2*(band l H (p x)-band l H (p x)*(G (p x)).re*(F x).re-
        band l H (p x)*(G (p x)).im*(F x).im) := by
    funext x
    by_cases hx : x ∈ shell p l H
    · have hx' : p x ∈ shell id l H := hx
      simp only [band,indicator_of_mem hx,indicator_of_mem hx',one_mul]
      exact chord _ _ (hu x) (hv _)
    have hx' : p x ∉ shell id l H := hx
    simp [band,hx,hx']
  have hir : Integrable (fun x => band l H (p x)-band l H (p x)*(G (p x)).re*(F x).re) μ :=
    hi'.sub hr'
  rw [← integrable_indicator_iff (shell_measurable hp l H),← integral_indicator
    (shell_measurable hp l H),he,integral_const_mul,integral_sub hir hj',
    integral_sub hi' hr',← hρ,integral_map hp.aemeasurable hi.aestronglyMeasurable]
  exact ⟨(hir.sub hj').const_mul _,rfl⟩

private lemma weight_error (hp : Measurable p) (hρ : μ.map p = momentumMeasure)
    {u : X → ℝ} (hu : Measurable u) (hb : ∀ x, ‖u x‖ ≤ 1) {g f : ℝ → ℝ}
    (hg : Integrable g momentumMeasure) (hf : Integrable f momentumMeasure) :
    dist (∫ x, g (p x)*u x ∂μ) (∫ x, f (p x)*u x ∂μ) ≤
      ∫ z, ‖g z - f z‖ ∂momentumMeasure := by
  rw [← hρ] at hg hf ⊢
  have hi : Integrable (fun x => g (p x)*u x) μ :=
    (hg.comp_measurable hp).mul_bdd hu.aestronglyMeasurable (.of_forall hb)
  have hj : Integrable (fun x => f (p x)*u x) μ :=
    (hf.comp_measurable hp).mul_bdd hu.aestronglyMeasurable (.of_forall hb)
  rw [dist_eq_norm,← integral_sub hi hj,
    integral_map (f := fun z => ‖g z-f z‖) hp.aemeasurable (hg.sub hf).norm.aestronglyMeasurable]
  apply (norm_integral_le_integral_norm _).trans
  refine integral_mono (hi.sub hj).norm ((hg.sub hf).norm.comp_measurable hp) ?_
  intro x
  change ‖g (p x)*u x - f (p x)*u x‖ ≤ ‖g (p x)-f (p x)‖
  rw [← sub_mul,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hb x)

variable {W : Filter ℝ} {ν : ℝ → Measure X}

private lemma moving (hp : Measurable p) (hρ : ∀ N, (ν N).map p = momentumMeasure)
    (hw : W ≤ atTop) {u : ℝ → X → ℝ} (hu : ∀ N, Measurable (u N)) (hb : ∀ N x, ‖u N x‖ ≤ 1)
    {g : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (hg : ∀ N, Measurable (g N)) (hg' : ∀ N z, ‖g N z‖ ≤ 1)
    (hf : Measurable f) (hf' : ∀ z, ‖f z‖ ≤ 1)
    (ht : ∀ z, Tendsto (fun N => g N z) atTop (𝓝 (f z)))
    (hl : 0 < l) (H : ℝ) {a : ℝ}
    (hc : Tendsto (fun N => ∫ x, band l H (p x) * f (p x) * u N x ∂ν N) W (𝓝 a)) :
    Tendsto (fun N => ∫ x, band l H (p x) * g N (p x) * u N x ∂ν N) W (𝓝 a) := by
  let E (N z : ℝ) := ‖band l H z * g N z - band l H z * f z‖
  have hi (N : ℝ) := band_fun (hg N) (hg' N) hl H
  have hj := band_fun hf hf' hl H
  have hE : Tendsto (fun N => ∫ z, E N z ∂momentumMeasure) atTop (𝓝 0) := by
    have hd : Tendsto (fun N => ∫ z, E N z ∂momentumMeasure) atTop
        (𝓝 (∫ _z, (0:ℝ) ∂momentumMeasure)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun z => ‖band l H z‖*2)
        (.of_forall fun N => ((hi N).sub hj).norm.aestronglyMeasurable) ?_
        ((band_integrable hl H).norm.mul_const _) (.of_forall fun z => ?_)
      · refine .of_forall fun N => .of_forall fun z => ?_
        unfold E
        rw [norm_norm,← mul_sub,norm_mul]
        exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by
          linarith only [hg' N z,hf' z])) (norm_nonneg _)
      · simpa only [sub_self,norm_zero] using
          (((ht z).const_mul (band l H z)).sub_const (band l H z*f z)).norm
    simpa using hd
  refine (tendsto_iff_dist_tendsto_zero.mpr ?_)
  have hh := (hE.mono_left hw).add (tendsto_iff_dist_tendsto_zero.mp hc)
  rw [add_zero] at hh
  exact squeeze_zero (fun _ => dist_nonneg) (fun N =>
    (dist_triangle _ _ _).trans (add_le_add_left
      (weight_error hp (hρ N) (hu N) (hb N) (hi N) hj) _)) hh

variable {P : Measure Y} {q : Y → ℝ} {U : ℝ → X → ℂ} {V : Y → ℂ}
  {G' : ℝ → ℝ → ℂ}

theorem shell_limit (hw : W ≤ atTop) (hp : Measurable p)
    (hρ : ∀ N, (ν N).map p = momentumMeasure)
    (hq : Measurable q) (hQ : P.map q = momentumMeasure)
    (hm : ∀ N, Measurable (U N)) (hu : ∀ N x, ‖U N x‖ = 1)
    (hm' : Measurable V) (hv : ∀ y, ‖V y‖ = 1)
    (hG : Measurable G) (huG : ∀ z, ‖G z‖ = 1)
    (hG' : ∀ N, Measurable (G' N)) (huG' : ∀ N z, ‖G' N z‖ = 1)
    (ht : ∀ z, Tendsto (fun N => G' N z) atTop (𝓝 (G z)))
    (hc : ∀ (f : ℂ → ℝ) (g : ℝ → ℝ), Continuous f → Integrable g momentumMeasure →
      Tendsto (fun N => ∫ x, g (p x)*f (U N x) ∂ν N) W (𝓝 (∫ y, g (q y)*f (V y) ∂P)))
    (hl : 0 < l) (H : ℝ) :
    Tendsto (fun N => ∫ x in shell p l H, ‖U N x-G' N (p x)‖^2 ∂ν N) W
      (𝓝 (∫ y in shell q l H, ‖V y-G (q y)‖^2 ∂P)) := by
  rw [(shell_formula hq hQ hm' hv hG huG hl H).2]
  have hs (f : ℂ → ℝ) (hf : Continuous f) (h₁ : ∀ z, ‖z‖ = 1 → ‖f z‖ ≤ 1) :
      Tendsto (fun N => ∫ x, band l H (p x)*f (G' N (p x))*f (U N x) ∂ν N) W
        (𝓝 (∫ y, band l H (q y)*f (G (q y))*f (V y) ∂P)) :=
    moving hp hρ hw (u := fun N x => f (U N x)) (g := fun N z => f (G' N z))
      (f := fun z => f (G z)) (fun N => hf.measurable.comp (hm N))
      (fun N x => h₁ _ (hu N x)) (fun N => hf.measurable.comp (hG' N))
      (fun N z => h₁ _ (huG' N z)) (hf.measurable.comp hG) (fun z => h₁ _ (huG z))
      (fun z => (hf.tendsto _).comp (ht z)) hl H
      (hc f _ hf (band_fun (hf.measurable.comp hG) (fun z => h₁ _ (huG z)) hl H))
  have hr := hs Complex.re Complex.continuous_re re_bound
  have hj := hs Complex.im Complex.continuous_im im_bound
  refine (((tendsto_const_nhds.sub hr).sub hj).const_mul _).congr' ?_
  exact .of_forall fun N => (shell_formula hp (hρ N) (hm N) (hu N) (hG' N) (huG' N) hl H).2.symm

/-- Passing to the limit in a global upper bound needs no uniform control
of the discrepancy near the singularity. Only the limit law must give zero
mass to zero momentum. -/
theorem transfer [W.NeBot] (hw : W ≤ atTop) (hp : Measurable p)
    (hρ : ∀ N, (ν N).map p = momentumMeasure)
    (hq : Measurable q) (hQ : P.map q = momentumMeasure) (hz : ∀ᵐ y ∂P, q y ≠ 0)
    (hm : ∀ N, Measurable (U N)) (hu : ∀ N x, ‖U N x‖ = 1)
    (hm' : Measurable V) (hv : ∀ y, ‖V y‖ = 1)
    (hG : Measurable G) (huG : ∀ z, ‖G z‖ = 1)
    (hG' : ∀ N, Measurable (G' N)) (huG' : ∀ N z, ‖G' N z‖ = 1)
    (ht : ∀ z, Tendsto (fun N => G' N z) atTop (𝓝 (G z)))
    (hc : ∀ (f : ℂ → ℝ) (g : ℝ → ℝ), Continuous f → Integrable g momentumMeasure →
      Tendsto (fun N => ∫ x, g (p x)*f (U N x) ∂ν N) W (𝓝 (∫ y, g (q y)*f (V y) ∂P)))
    {ε : ℝ} (he : ∀ᶠ N : ℝ in atTop, Integrable (fun x => ‖U N x-G' N (p x)‖^2) (ν N) ∧
      (∫ x, ‖U N x-G' N (p x)‖^2 ∂ν N) ≤ ε) :
    Integrable (fun y => ‖V y-G (q y)‖^2) P ∧ (∫ y, ‖V y-G (q y)‖^2 ∂P) ≤ ε := by
  refine recover_le hq hz ((hm'.sub (hG.comp hq)).norm.pow_const _) (fun y => sq_nonneg _) ?_
  intro l H hl _
  refine ⟨(shell_formula hq hQ hm' hv hG huG hl H).1,
    le_of_tendsto (shell_limit hw hp hρ hq hQ hm hu hm' hv hG huG hG' huG' ht hc hl H) ?_⟩
  filter_upwards [he.filter_mono hw] with N hN
  exact (setIntegral_le_integral hN.1 (.of_forall fun x => sq_nonneg _)).trans hN.2

end Chord

end Kpz.Headline.Static
