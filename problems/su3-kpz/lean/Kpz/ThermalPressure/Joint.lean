import Kpz.ThermalPressure.Chart

/-!
# Joint analyticity of an end insertion with a varying spectral parameter
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open Kpz.Yangian.Thermodynamic
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


variable {η θ : Bond d} {r C : ℝ} {w : ℂ}

set_option maxHeartbeats 500000 in
lemma Disk.insertion (h : Disk η θ r C) {X Y : ℂ → Term α d}
    (ha : AnalyticAt ℂ X w) (hb : AnalyticAt ℂ Y w)
    (hu : ‖X w‖ + ‖Y w‖ < 1) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => gauge η θ p.2 (X p.1) (Y p.1)) (w,0) := by
  have hh : ∀ᶠ u in 𝓝 w, ‖X u‖+‖Y u‖ < 1 :=
    ((ha.continuousAt.norm).add hb.continuousAt.norm).eventually (gt_mem_nhds hu)
  obtain ⟨s,hs,hm⟩ := Metric.mem_nhds_iff.mp
    (hh.and (ha.eventually_analyticAt.and hb.eventually_analyticAt))
  let f := fun p : ℂ × ℂ => gauge η θ p.1 (X p.2) (Y p.2)
  have hg : AnalyticAt ℂ f (0,w) := by
    refine analytic_limit (F := quotients (numerator η θ X Y) (openPartition η θ)) h.radius hs ?_ ?_
    · filter_upwards [h.free,(openPartition_normalized η θ).entire.holomorphic] with n hn hd
      have hm₁ : DifferentiableOn ℂ X (ball w s) :=
        fun v hv => (hm hv).2.1.differentiableAt.differentiableWithinAt
      have hm₂ : DifferentiableOn ℂ Y (ball w s) :=
        fun v hv => (hm hv).2.2.differentiableAt.differentiableWithinAt
      exact quotients_hd hd hn (numerator_differentiable η θ X Y hm₁ hm₂ n)
    · refine (h.uniform.comp (fun p : ℂ × ℂ => (p.1, entry η θ (X p.2) (Y p.2)))).mono ?_
      exact fun p hp => ⟨hp.1,entry_mem _ _ (hm hp.2).1.le⟩
  let σ := (ContinuousLinearMap.snd ℂ ℂ ℂ).prod (ContinuousLinearMap.fst ℂ ℂ ℂ)
  have hg' : AnalyticAt ℂ (fun p => f (p.2,p.1)) (w,0) := by
    have hv : AnalyticAt ℂ (fun p : ℂ × ℂ => (p.2,p.1)) (w,0) := σ.analyticAt _
    exact hg.comp_of_eq hv rfl
  exact hg'

lemma analytic_moment {F : ℂ → ℂ → ℂ} (h : AnalyticAt ℂ
    (fun p : ℂ × ℂ => F p.1 p.2) (w,0)) (n : ℕ) :
    AnalyticAt ℂ (fun z => iteratedDeriv n (F z) 0) w :=
  AnalyticAt.comp₂ (f := fun x : ℂ => x) (g := fun _ : ℂ => (0:ℂ))
    (x := w) (analytic_vertical h n) analyticAt_id analyticAt_const

lemma analytic_insertion {F : ℂ → ℂ → ℂ} (h : AnalyticAt ℂ
    (fun p : ℂ × ℂ => F p.1 p.2) (w,0)) (he : F w 0 ≠ 0) :
    AnalyticAt ℂ (fun z => F z 0 - 1) w ∧
    AnalyticAt ℂ (fun z => slope (F z)) w ∧
    AnalyticAt ℂ (fun z => bend (F z)) w := by
  have h₀ : AnalyticAt ℂ (fun z => F z 0) w := by simpa using analytic_moment h 0
  have h₁ : AnalyticAt ℂ (fun z => deriv (F z) 0) w := by simpa using analytic_moment h 1
  have h₂ : AnalyticAt ℂ (fun z => deriv (deriv (F z)) 0) w := by
    simpa [iteratedDeriv_succ] using analytic_moment h 2
  exact ⟨h₀.sub analyticAt_const,h₁.div h₀ he,(h₂.div h₀ he).sub ((h₁.div h₀ he).pow 2)⟩

end Kpz.ThermalPressure
