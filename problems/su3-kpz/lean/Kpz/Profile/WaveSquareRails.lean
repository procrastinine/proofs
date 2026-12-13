import Kpz.Profile.WaveSquareFinite
import Kpz.Profile.WaveSquareSites

/-!
# The finite analytic trace test

The expectation of the normalized trace at the angular parameter is
analytic on the unit disk. Its curvature at the origin is exactly the
variance of the two currents on the rectangle, including the finite
dimension correction.
-/

noncomputable section

open Matrix Filter Metric Set MeasureTheory Kpz.Profile.Scatter
open scoped Topology Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {n : ℕ} {Ω : Type*} [TopologicalSpace Ω]

theorem patch_disk {P : Ω → SquareMatrix n} {f : ℂ → ℂ} (hp : Continuous P)
    (hf : ∀ z, ‖z‖ ≤ 1 → DifferentiableAt ℂ f z) :
    DiskFamily (fun ω z => patch (P ω) (f z)) := by
  constructor
  · intro ω z hz i j
    have hd := hf z hz
    simp only [patch,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply]
    exact (hd.neg.div_const (n:ℂ)).cexp.mul
      ((hd.cexp.sub_const 1).mul_const (P ω i j) |>.const_add ((1 : SquareMatrix n) i j))
  intro ω z hz i j
  have hc : ContinuousAt (fun p : Ω × ℂ => f p.2) (ω,z) :=
    (hf z hz).continuousAt.comp (f := Prod.snd) continuous_snd.continuousAt
  have ha : ContinuousAt (fun p : Ω × ℂ => P p.1 i j) (ω,z) :=
    ((hp.matrix_elem i j).comp continuous_fst).continuousAt
  simp only [patch,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply]
  exact (hc.neg.div_const (n:ℂ)).cexp.mul
    (continuousAt_const.add ((hc.cexp.sub continuousAt_const).mul ha))

variable {ι : Type} {s : ι → RowLabel} {R : ℝ}
  (hs : ∀ i, Small R (s i)) (L M : List ι)

theorem rail_disk :
    DiskFamily (fun p : ι → Plane (Fin n) => rail hs L p) := by
  induction L with
  | nil => exact DiskFamily.one
  | cons i L ih =>
    exact (patch_disk (continuous_apply i).subtype_val (fun _ => (hs i).regular_at)).mul ih

theorem back_disk {T : Ω → ι → Plane (Fin n)} (hc : Continuous T) :
    DiskFamily (fun ω => back hs M (T ω)) := by
  induction M with
  | nil => exact DiskFamily.one
  | cons i M ih =>
    change DiskFamily (fun ω z => back hs (i :: M) (T ω) z)
    simp_rw [show ∀ ω z, back hs (i :: M) (T ω) z =
      back hs M (T ω) z * patch (T ω i).val (-(Argument.rational R (s i) (hs i)).value z)
      from fun ω z => back_cons hs M (T ω) z i]
    exact ih.mul (patch_disk ((continuous_apply i).comp hc).subtype_val
      (fun z hz => ((hs i).regular_at hz).neg))

namespace Rectangle

variable [Fintype ι] [NeZero n] {L M} (D : Rectangle n s L M)

theorem disk : DiskFamily (fun p z => relative hs L M D.map p (-z)) :=
  ((back_disk hs M D.continuous).mul (rail_disk hs L)).reflect

def observation (z : ℂ) :=
  ∫ p, Square.normalized (relative hs L M D.map p (-z)) ∂ArrayLaw n ι

theorem observation_analytic :
    AnalyticOnNhd ℂ (D.observation hs) (ball 0 1) :=
  ((D.disk hs).sample (μ := ArrayLaw n ι)).analytic

theorem observation_curvature (hn : 1 < n) (hr : 0 < R) :
    (iteratedDeriv 2 (D.observation hs) 0).re =
      -(R^2 * ((1-((n:ℝ)^2)⁻¹)*(duration n s L + duration n s M - 2 * D.covariance))) := by
  have hu := (D.input (fun i => (hs i).negate)).negate
  have he : relative (fun i => (hs i).negate) L M D.map =
      (fun p z => relative hs L M D.map p (-z)) := by
    funext p z
    exact relative_negate hs D.map p z
  rw [he] at hu
  have hh := (D.disk hs).curvature hu hr
  unfold observation
  simpa only [work,neg_mul_neg,← D.variance hn,probe] using! hh

end Rectangle

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
