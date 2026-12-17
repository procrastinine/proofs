import Kpz.ThermalPressure.Remainder

/-!
# Holomorphic dependence of the limiting second coefficient on the bulk coupling
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open Kpz.Yangian.Thermodynamic
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


lemma analytic_vertical {f : ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (hf : AnalyticAt ℂ f p) (n : ℕ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => iteratedDeriv n (fun w => f (p.1,w)) p.2) p := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    let F := fun p : ℂ × ℂ => iteratedDeriv n (fun w => f (p.1,w)) p.2
    let L : ((ℂ × ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (0,1)
    refine ((L.analyticAt _).fun_comp ih.fderiv).congr ?_
    filter_upwards [ih.eventually_analyticAt] with q hq
    have hw : HasDerivAt (fun w => (q.1,w)) (0,1) q.2 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
    have hg : HasFDerivAt F (fderiv ℂ F q) q := hq.differentiableAt.hasFDerivAt
    rw [iteratedDeriv_succ]
    exact (hg.comp_hasDerivAt q.2 hw).deriv.symm

lemma vertical_at {F : ℂ → ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ (fun p : ℂ × ℂ => F p.1 p.2) (z,0)) :
    AnalyticAt ℂ (fun y => secondCoeff (F y)) z := by
  have ht := AnalyticAt.comp₂ (f := fun x : ℂ => x) (g := fun _ : ℂ => (0:ℂ))
    (x := z) (analytic_vertical hf 2) analyticAt_id analyticAt_const
  simp only [secondCoeff_eq]
  exact (analyticAt_const (v := (2:ℂ)⁻¹)).fun_mul ht

lemma quotients_hd {P : ℕ → ℂ → ℂ} {N : ℕ → ℂ → ℂ → ℂ} {s t : Set ℂ}
    {n : ℕ} (hp : Differentiable ℂ (P n)) (hn : ∀ y ∈ t, P n y ≠ 0)
    (ha : DifferentiableOn ℂ (fun p : ℂ × ℂ => N n p.1 p.2) (Set.univ ×ˢ s)) :
    DifferentiableOn ℂ (quotients N P n) (t ×ˢ s) := by
  have hm : DifferentiableOn ℂ (fun p : ℂ × ℂ => N n p.1 p.2)
      (t ×ˢ s) := ha.mono (fun _ h => ⟨trivial,h.2⟩)
  have hg : Differentiable ℂ (fun p : ℂ × ℂ => P n p.1) :=
    hp.comp (show Differentiable ℂ (fun p : ℂ × ℂ => p.1) from differentiable_fst)
  intro p h
  have hinv : DifferentiableAt ℂ (fun z : ℂ => z⁻¹) (P n p.1) :=
    differentiableAt_inv_iff.mpr (hn _ h.1)
  rw [show quotients N P n = (fun p : ℂ × ℂ => N n p.1 p.2) *
    ((fun z : ℂ => z⁻¹) ∘ fun p => P n p.1) by funext q; exact div_eq_mul_inv _ _]
  exact (hm p h).mul (hinv.comp p (hg p)).differentiableWithinAt

variable {η θ : Bond d} {r C : ℝ} {z : ℂ} {X Y : Term α d}

namespace Disk

variable (h : Disk η θ r C)

include h

theorem gauge_diff (hx : ‖X‖+‖Y‖ ≤ 1) :
    DifferentiableOn ℂ (fun z => gauge η θ z X Y) (ball 0 r) := by
  have hu : TendstoUniformlyOn (fun n z => finite η θ n (z,entry η θ X Y))
      (fun z => gauge η θ z X Y) atTop (ball 0 r) :=
    (h.uniform.comp (fun z => (z,entry η θ X Y))).mono fun z hz => ⟨hz,entry_mem _ _ hx⟩
  apply hu.tendstoLocallyUniformlyOn.differentiableOn _ isOpen_ball
  filter_upwards [h.free,(openPartition_normalized η θ).entire.holomorphic,
    eventually_ge_atTop 1] with n hn hd hn'
  have hc := (controlled_bound η θ (fun _ => X) (fun _ => Y) (w := 0) zero_le_one hx hn').1
  exact hc.differentiableOn.div hd.differentiableOn hn

theorem joint (hz : z ∈ ball (0:ℂ) r) (X Y : Term α d) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => test η θ p.1 X Y p.2) (z,0) := by
  obtain ⟨t,ht,hm⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hz)
  let s := (‖X‖+‖Y‖+1)⁻¹
  have hs : 0 < s := by unfold s;positivity
  have he : s * (‖X‖+‖Y‖) ≤ 1 := by
    unfold s
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  let A := fun w : ℂ => w • X
  let B := fun w : ℂ => w • Y
  refine analytic_limit (F := quotients (numerator η θ A B) (openPartition η θ)) ht hs ?_ ?_
  · filter_upwards [h.free,(openPartition_normalized η θ).entire.holomorphic] with n hn hd
    have ha := numerator_differentiable η θ A B (s := ball 0 s)
      (by unfold A;fun_prop) (by unfold B;fun_prop) n
    exact quotients_hd hd (fun _ h => hn _ (hm h)) ha
  · refine (h.uniform.comp (fun p : ℂ × ℂ => (p.1, entry η θ (A p.2) (B p.2)))).mono ?_
    intro p hp
    refine ⟨hm hp.1,entry_mem _ _ ?_⟩
    rw [size_entry]
    exact (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hp.2).le (by positivity)).trans he

theorem quad_analytic (hz : z ∈ ball (0:ℂ) r) (X Y : Term α d) :
    AnalyticAt ℂ (fun z => quad η θ z X Y) z := by
  exact vertical_at (F := fun z => test η θ z X Y) (h.joint hz X Y)

theorem bare_analytic (hz : z ∈ ball (0:ℂ) r) (X Y : One d) :
    AnalyticAt ℂ (fun z => bare η θ z X Y) z := h.quad_analytic hz _ _

end Disk

end Kpz.ThermalPressure
