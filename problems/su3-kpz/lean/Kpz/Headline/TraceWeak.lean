import Kpz.Headline.TraceConditional
import Kpz.Headline.TraceShells

/-!
# Local limits of spectral rows preserve the full product isometry

Only bounded products on compact momentum windows avoiding zero enter
the convergence assumption. A uniform small-momentum estimate and the
integrable tail of the cut measure suffice to identify all the limiting
norms, including at the singular endpoint.
-/

noncomputable section

open Real Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory ComplexConjugate

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.LaxFamily Kpz.Transport Kpz.Rows.Gate
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Clock Kpz.Profile.UniformColour.Certificate.Clock.Data

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] {κ : Kernel ℝ Ω}
  {d n m : ℕ} [NeZero d] {S : Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {J : JointRows hS q Q κ} {D : Cut Y}
  {F : Y → Fin (d-1) → ℝ × ℝ → ℂ} {W : Filter ℝ}
  {r : Fin m → RowLabel} {L M : List (Fin m)}

variable [IsMarkovKernel κ]

/-- The filter permits joint or subsequential limits. Only bounded
observables on finite windows need to converge. -/
def LocalRows (J : JointRows hS q Q κ) (W : Filter ℝ) (D : Cut Y)
    (F : Y → Fin (d-1) → ℝ × ℝ → ℂ) : Prop :=
  ∀ (m : ℕ) (a : Fin m → Fin (d-1)) (r : Fin m → RowLabel) (L M : List (Fin m)),
    (L++M).Nodup → Function.Injective (fun i => (r i).v) → (∀ i, (r i).r ≤ 1) →
    ∀ l H : ℝ, 0 < l → 0 < H →
      Tendsto (fun N => ∫ z in shell Prod.fst l H, distance (modes J N) a r L M z
        ∂momentumMeasure ⊗ₘ chartKernel κ N) W
        (𝓝 (∫ y in shell (D.p 0) l H, distance F a r L M y ∂D.ν))

theorem chart_limit (J : JointRows hS q Q κ) (a : Fin m → Fin (d-1))
    (hn : (L++M).Nodup) (hr : Function.Injective fun i => (r i).v)
    (hw : ∀ i, (r i).r ≤ 1) :
    Tendsto (fun N => ∫ z, distance (modes J N) a r L M z
      ∂momentumMeasure ⊗ₘ chartKernel κ N) atTop (𝓝 (2*planeCost (height ∘ a) Q L M r)) := by
  refine (rows_limit J a hn hr hw).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact (chart_integral κ hN
    (distance_measurable (rows_measurable J N) a r L M)).symm

variable [NeBot W]

theorem LocalRows.window (h : LocalRows J W D F) (hw' : W ≤ atTop)
    (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0)
    (a : Fin m → Fin (d-1)) (hn : (L++M).Nodup) (hr : Function.Injective fun i => (r i).v)
    (hw : ∀ i, (r i).r ≤ 1) {l H : ℝ} (hl : 0 < l) (hH : 0 < H) :
    let u := ∫ y in shell (D.p 0) l H, distance F a r L M y ∂D.ν
    let v := 2*planeCost (height ∘ a) Q L M r
    u ≤ listSize d r*H ∧ u ≤ v ∧ v ≤ u + (listSize d r*l + 4/H) := by
  have hu := h m a r L M hn hr hw l H hl hH
  have hv := (chart_limit J a hn hr hw).mono_left hw'
  obtain ⟨R,hg⟩ := fixed_geometry hr hw
  have ha : 0 ≤ listSize d r := by unfold listSize rowSize; positivity
  have hb := (eventually_gt_atTop 0).and (hg.and (conditional_list J hh ht hq a r L M))
  have hc := ((hb.filter_mono hw').mono fun N hN =>
      trim (κ := chartKernel κ N) (f := distance (modes J N) a r L M) ha
        ((chart_integrable κ hN.1 (distance_measurable (rows_measurable J N) a r L M)).mpr
          (rows_error J a hn hN.2.1).1)
        (fun y => ⟨sq_nonneg _,distance_upper (modes_unit J N) a r L M y⟩) hN.2.2 hl hH)
  exact ⟨le_of_tendsto hu (hc.mono fun _ he => he.1),
    le_of_tendsto_of_tendsto hu hv (hc.mono fun _ he => he.2.1),
    le_of_tendsto_of_tendsto hv (hu.add_const _) (hc.mono fun _ he => he.2.2)⟩

theorem LocalRows.isometry_on_shells (h : LocalRows J W D F) (hw' : W ≤ atTop)
    (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0)
    (hp : Measurable (D.p 0))
    (hfin : ∀ l H : ℝ, 0 < l → 0 < H → IntegrableOn (fun _ => (1:ℝ)) (shell (D.p 0) l H) D.ν)
    (hz : ∀ᵐ y ∂D.ν, D.p 0 y ≠ 0)
    (hm : ∀ i z, Measurable (fun y => F y i z))
    (hu : ∀ y i z, ‖F y i z‖ = 1) : Isometry D F Q := by
  intro m a r L M hn hr hw
  have hm' := distance_measurable_at hm a r L M
  refine recover (A := listSize d r) hp hz hm' (fun _ => sq_nonneg _) ?_
  intro l H hl hH
  have hb := h.window hw' hh ht hq a hn hr hw hl hH
  refine ⟨?_,hb.2⟩
  refine ((hfin _ _ hl hH).const_mul (4:ℝ)).mono'
    hm'.aestronglyMeasurable (.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (by unfold distance; positivity),mul_one]
  exact distance_upper hu a r L M y

theorem LocalRows.gram_on_shells (h : LocalRows J W D F) (hw' : W ≤ atTop)
    (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0)
    (hfin : ∀ l H : ℝ, 0 < l → 0 < H → IntegrableOn (fun _ => (1:ℝ)) (shell (D.p 0) l H) D.ν)
    (hm : ∀ i z, Measurable (fun y => F y i z))
    (hu : ∀ y i z, ‖F y i z‖ = 1) : Gram D F (d/2) := by
  intro K hK i z hz
  let r : Fin 1 → RowLabel := fun _ => ⟨z.2,z.1,hz.1⟩
  let a : Fin 1 → Fin (d-1) := fun _ => i
  have hn : (([0] : List (Fin 1)) ++ []).Nodup := by simp
  have hr : Function.Injective fun j => (r j).v := fun _ _ _ => Subsingleton.elim _ _
  have hb := (h.window hw' hh ht hq a hn hr (fun _ => hz.2) (by positivity : 0 < K/2) hK).1
  have he : distance F a r [0] [] = fun y => 2*(1-(F y i z).re) := by
    funext y
    simpa [distance,Fin.prod_univ_one,r,a] using chord_sq (hu y i z)
  have hv : listSize d r = (d:ℝ)*rowSize z := by simp [listSize,r]
  have hm' : Measurable (fun y => 1-(F y i z).re) :=
    measurable_const.sub (Complex.continuous_re.measurable.comp (hm i z))
  refine ⟨?_,?_⟩
  · refine ((hfin (K/2) K (by positivity) hK).const_mul (2:ℝ)).mono'
      hm'.aestronglyMeasurable (.of_forall fun y => ?_)
    rw [Real.norm_eq_abs,mul_one]
    have hv' := Complex.abs_re_le_norm (F y i z)
    rw [hu] at hv'
    exact (abs_sub _ _).trans (by rw [abs_one]; linarith)
  rw [he,hv,integral_const_mul] at hb
  change (∫ y in shell (D.p 0) (K/2) K, 1-(F y i z).re ∂D.ν) ≤ _
  linarith only [hb]

theorem LocalRows.isometry (h : LocalRows J W D F) (hw' : W ≤ atTop)
    (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0)
    (hp : ∀ t, Measurable (D.p t)) (hs : ScaleLaw D) (hc : UnitCost D)
    (hz : ∀ᵐ y ∂D.ν, D.p 0 y ≠ 0)
    (hm : ∀ i, Measurable (fun z : Y × (ℝ × ℝ) => F z.1 i z.2))
    (hu : ∀ y i z, ‖F y i z‖ = 1) : Isometry D F Q := by
  exact h.isometry_on_shells hw' hh ht hq (hp 0)
    (fun _ _ hl hH => shell_finite hp hs hc hl hH) hz
    (fun i _ => (hm i).comp measurable_prodMk_right) hu

theorem LocalRows.gram (h : LocalRows J W D F) (hw' : W ≤ atTop)
    (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0)
    (hp : ∀ t, Measurable (D.p t)) (hs : ScaleLaw D) (hc : UnitCost D)
    (hm : ∀ i, Measurable (fun z : Y × (ℝ × ℝ) => F z.1 i z.2))
    (hu : ∀ y i z, ‖F y i z‖ = 1) : Gram D F (d/2) := by
  exact h.gram_on_shells hw' hh ht hq
    (fun _ _ hl hH => shell_finite hp hs hc hl hH)
    (fun i _ => (hm i).comp measurable_prodMk_right) hu

end Kpz.Headline.Static

