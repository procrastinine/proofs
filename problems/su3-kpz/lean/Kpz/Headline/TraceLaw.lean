import Kpz.Headline.TraceAnnealed
import Kpz.Headline.TraceTransport

/-!
# A static test on the physical spectrum

At fixed cutoff the full Poisson average is a single damped phase on
the spectral probability space. The measure used for the average has
exactly the continuum momentum marginal. Thus one can pass to the
classical cost while keeping the same momentum coordinates for all
widths.
-/

noncomputable section

open Real Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory ComplexConjugate

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.LaxFamily Kpz.Transport Kpz.Rows.Gate
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate.Clock
open Kpz.Profile.UniformColour.Certificate.Clock.Data

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}
  {d n : ℕ} [NeZero d] {S : Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {C : Cutoff} {B e N T : ℝ}

def modes (J : JointRows hS q Q κ) (N : ℝ) (p : ℝ × Ω) := rows J N (liftChart N p)

lemma modes_measurable (J : JointRows hS q Q κ) (N : ℝ) (a : Fin (d-1)) :
    Measurable (fun z : (ℝ × Ω) × (ℝ × ℝ) => modes J N z.1 a z.2) :=
  (rows_measurable J N a).comp (((liftChart_measurable N).comp measurable_fst).prodMk
    measurable_snd)

lemma modes_unit (J : JointRows hS q Q κ) (N : ℝ) (p : ℝ × Ω)
    (a : Fin (d-1)) (z : ℝ × ℝ) : ‖modes J N p a z‖ = 1 :=
  rows_unit J N _ a z

def test (J : JointRows hS q Q κ) (C : Cutoff) (x e t N : ℝ) (p : ℝ × Ω) :=
  damped (damping (stripWeight C d 0) (stripWeight C d 1) (modes J N) x e t p)
    (x*coordinate (stripWeight C d 0) (modes J N) e p)
    (t*coordinate (stripWeight C d 1) (modes J N) e p)

variable [IsMarkovKernel κ]

lemma modes_sample (J : JointRows hS q Q κ) (w : Window C d B e N)
    (x t : ℝ) (s : Sample (Mark d)) :
    let A := under (classicalRate C d e x t)
    let f := fun p => ‖1-sampleProduct (retained (modes J N) A p) s‖^2
    Integrable f (momentumMeasure ⊗ₘ chartKernel κ N) ∧
      (∫ p, f p ∂momentumMeasure ⊗ₘ chartKernel κ N) =
        2*quantumCost N κ (retained (rows J N) A) s := by
  intro A f
  let g := fun p => ‖1-sampleProduct (retained (rows J N) A p) s‖^2
  have hb := classical_bound J w x t
  have hm : Measurable g :=
    (measurable_const.sub ((joint_sampleProduct hb.measurable).comp
      (measurable_const (a := s) |>.prodMk measurable_id))).norm.pow_const 2
  have he (p : ℝ × Ω) :
      g p / Dk p.1^2 / N^2 = 2*(productCost (retained (rows J N) A) s p / N^2) := by
    unfold g productCost
    ring
  change Integrable (fun p => g (liftChart N p)) _ ∧
    (∫ p, g (liftChart N p) ∂momentumMeasure ⊗ₘ chartKernel κ N) = _
  rw [chart_integrable κ w.scale hm,chart_integral κ w.scale hm]
  simp_rw [he]
  refine ⟨((hb.product_integrable s).div_const _).const_mul _,?_⟩
  rw [integral_const_mul,integral_div,quantumCost]

variable [NeZero (d-1)]

theorem test_mean (J : JointRows hS q Q κ) (w : Window C d B e N) (x t : ℝ) :
    let A := under (classicalRate C d e (-x) t)
    let ρ := law d w.bounds.one e (-x) t
    Integrable (test J C x e t N) (momentumMeasure ⊗ₘ chartKernel κ N) ∧
      (∫ p, test J C x e t N p ∂momentumMeasure ⊗ₘ chartKernel κ N) =
        2*(∫ s, quantumCost N κ (retained (rows J N) A) s ∂sampleLaw ρ.mass ρ.normalize) := by
  intro A ρ
  let D : Cut (ℝ × Ω) :=
    ⟨momentumMeasure ⊗ₘ chartKernel κ N,fun _ p => -p.1,fun p => N^3*J.ω (liftChart N p)⟩
  have hb := classical_bound J w (-x) t
  let L := (retained_lists (D := D) (modes_measurable J N) (modes_unit J N) w x t _
    (hb.quantum_integrable ρ.mass ρ.normalize) (.of_forall (modes_sample J w (-x) t))).some
  let _ : SFinite D.ν := by change SFinite (momentumMeasure ⊗ₘ chartKernel κ N); infer_instance
  exact L.average.2

theorem test_limit (J : JointRows hS q Q κ) (w : Window C d B e T) (x t : ℝ) :
    Tendsto (fun N => ∫ p, test J C x e t N p ∂momentumMeasure ⊗ₘ chartKernel κ N) atTop
      (𝓝 (2*Cell.profile Q C w.bounds.one e (-x) t)) := by
  refine ((mean_limit J w (-x) t).const_mul 2).congr' ?_
  filter_upwards [eventually_ge_atTop (4/e),eventually_gt_atTop 0] with N hN hn
  have h : Window C d B e N :=
    ⟨w.bounds,w.dimension,w.positive,w.small,hn,(div_le_iff₀' w.positive).mp hN⟩
  exact (test_mean J h x t).2.symm

end Kpz.Headline.Static
