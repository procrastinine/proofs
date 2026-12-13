import Kpz.Headline.TraceLineKernel

/-!
# Continuity at coincident lines

A repeated rapidity is approached through distinct ones. The explicit
two-line overlap controls the error outside the zero-probability event
of orthogonal incoming lines. The bound is uniform on the whole
two-line probability space.
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set
open scoped Topology Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.PhaseWord
open Kpz.Profile.UniformColour

variable {d : ℕ} [NeZero d] {P R : Plane (Fin d)} {Q : Matrix (Fin d) (Fin d) ℂ}

/-- The conditional displacement costs at most the squared sine of
the angle between the exchanged and incoming lines. -/
lemma lineError_bound (Q : Matrix (Fin d) (Fin d) ℂ)
    (a b : RowLabel) (hne : a.v ≠ b.v) (heq : a.r = b.r)
    (hp : P ∈ orbit (firstLine d)) (hr : R ∈ orbit (firstLine d)) :
    lineError Q a b (P,R) ≤ (b.r * ‖probe Q‖)^2 *
      ((1-overlap P R)*lineGap a b / (lineGap a b + a.r*b.r*overlap P R)) := by
  let U := (exchangePair a b hne (P,R)).1
  have h := (Complex.abs_re_le_norm (probe Q (U.val-R.val))).trans
    ((probe Q).le_opNorm (U.val-R.val))
  change (a.r * (trace (Q*U.val)).re - b.r*(trace (Q*R.val)).re)^2 ≤ _
  rw [← line_overlap a b hne hp hr,← line_distance (output_line a b hne hp R) hr,
    heq,← mul_sub,← Complex.sub_re,← trace_sub,← Matrix.mul_sub,
    ← mul_pow,← sq_abs (b.r * (trace (Q * (U.val-R.val))).re)]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  rw [abs_mul,abs_of_pos b.positive,mul_assoc]
  exact mul_le_mul_of_nonneg_left h b.positive.le

private lemma lineRatio_le (a b : RowLabel) (hne : a.v ≠ b.v)
    (hp : P ∈ orbit (firstLine d)) (hr : R ∈ orbit (firstLine d)) :
    (1-overlap P R)*lineGap a b / (lineGap a b + a.r*b.r*overlap P R) ≤ 1 := by
  rw [← line_overlap a b hne hp hr]
  exact sub_le_self _ (overlap_nonneg (output_line a b hne hp R) hr)

theorem lineError_limit (hd : 2 ≤ d) (Q : Matrix (Fin d) (Fin d) ℂ) (b : RowLabel) :
    Tendsto (fun u => ∫ p, lineError Q ⟨u,b.r,b.positive⟩ b p ∂lines d) (𝓝[≠] b.v)
      (𝓝 0) := by
  let a := fun u : ℝ => (⟨u,b.r,b.positive⟩ : RowLabel)
  let B := (b.r * ‖probe Q‖)^2
  have he : ∀ᶠ u in 𝓝[≠] b.v, u ≠ b.v := self_mem_nhdsWithin
  have ha : ∀ᵐ p ∂lines d, p.1 ∈ orbit (firstLine d) ∧ p.2 ∈ orbit (firstLine d) :=
    (Measure.quasiMeasurePreserving_fst.ae (orbitLaw_supported _)).and
      (Measure.quasiMeasurePreserving_snd.ae (orbitLaw_supported _))
  rw [← integral_zero (μ := lines d) (G := ℝ)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    (he.mono fun u hu => (lineError_continuous Q (a u) b hu).aestronglyMeasurable)
    ?_ (integrable_const B) ?_
  · filter_upwards [he] with u hu
    filter_upwards [ha] with p hp
    rw [Real.norm_of_nonneg (by unfold lineError; positivity)]
    exact (lineError_bound Q (a u) b hu rfl hp.1 hp.2).trans
      (mul_le_of_le_one_right (sq_nonneg _) (lineRatio_le (a u) b hu hp.1 hp.2))
  filter_upwards [ha,lines_positive hd] with p hp hx
  let f := fun u => B * ((1-overlap p.1 p.2)*lineGap (a u) b /
    (lineGap (a u) b + (a u).r*b.r*overlap p.1 p.2))
  have hf : ContinuousAt f b.v := by
    have ht : lineGap (a b.v) b + (a b.v).r*b.r*overlap p.1 p.2 ≠ 0 := by
      have := b.positive
      unfold lineGap a
      dsimp only
      positivity
    have h₁ : Continuous (fun u => (1-overlap p.1 p.2)*lineGap (a u) b) := by
      simp only [lineGap,a]; fun_prop
    have h₂ : Continuous (fun u => lineGap (a u) b + (a u).r*b.r*overlap p.1 p.2) := by
      simp only [lineGap,a]; fun_prop
    exact continuousAt_const.mul (h₁.continuousAt.div h₂.continuousAt ht)
  have hlim : Tendsto f (𝓝[≠] b.v) (𝓝 0) := by
    simpa only [show f b.v = 0 by simp [f,lineGap,a]] using
      (hf.tendsto.mono_left (nhdsWithin_le_nhds (s := {b.v}ᶜ)))
  exact squeeze_zero' (.of_forall fun _ => sq_nonneg _)
    (he.mono fun u hu => lineError_bound Q (a u) b hu rfl hp.1 hp.2) hlim

variable [NeZero (d-1)] {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω}
    {F : Ω → Fin (d-1) → ℝ × ℝ → ℂ}

theorem Isometry.line_continuous (h : Isometry D F Q) (hu : ∀ y i z, ‖F y i z‖ = 1)
    (hd : 2 ≤ d) {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) (v : ℝ) :
    (∀ b : ℝ, Integrable (fun y => ‖F y 0 (r,b)-F y 0 (r,v)‖^2) D.ν) ∧
      Tendsto (fun b => ∫ y, ‖F y 0 (r,b)-F y 0 (r,v)‖^2 ∂D.ν) (𝓝 v) (𝓝 0) := by
  let g := fun b => ∫ y, ‖F y 0 (r,b)-F y 0 (r,v)‖^2 ∂D.ν
  let a := fun u => (⟨u,r,hr.1⟩ : RowLabel)
  constructor
  · intro b
    by_cases hb : b = v
    · simp [hb]
    exact (h.two_lines hu (a b) (a v) hr.2 hr.2 hb).1
  have hv : g v = 0 := by simp [g]
  change Tendsto g (𝓝 v) (𝓝 0)
  rw [← hv]
  apply continuousAt_iff_punctured_nhds.mpr
  rw [hv]
  refine (lineError_limit hd Q (a v)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu'
  exact (h.two_lines hu (a u) (a v) hr.2 hr.2 hu').2.symm

end Kpz.Headline.Static
